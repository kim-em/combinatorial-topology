module

public import Diagram.Theory.Normalize.Canonical

/-!
# Diagram.Theory.Normalize.LBundle — bundles with cross labels, exact law-free pins

PLAN §7.2 N2 over a base, the first step towards towers of height `n`
(brief N-towerN, steps 1a and 1b).

From height 3 up, reclassifying a normalised top bundle puts morphism labels on the
lower bundle's **cross-fibre incidences**, not only on its fibre legs.  An
`OBundle` with fibre labels has no room for them, so this file adds them.

* **`OBundle.Cross B M`**: one cross label in `M.Mor` per base arrow `a` and per
  position `x` of the source fibre `len (src a)`.  It labels the cross incidence
  of the total poset that starts at `(src a, x)`.
* **Strict pullback of all three labels.**  An `LBundle` coarsening
  (`LBCoarsening B X cr`) is a fibrewise labelled coarsening that is forward closed
  (so the singular functions descend), with the fibre labels *and* the cross labels
  pulled back on the nose.  The cross label at `(a, x)` is the coarse cross label
  at `(a, c x)`, where `c` is the coarsening of the source fibre
  (`LBCoarsening.coarseCross_map`).
* **Exact, law-free pins** (`pin`).  A source singular `j` may be deleted only if,
  for every outgoing arrow, the cross labels at `r_j`, `s_j` and `r_{j+1}` are
  equal.  The condition is exact: it is necessary (`LBCoarsening.cross_eq_of_deleted`)
  and, with fibrewise triviality and forward closure, sufficient
  (`LBCoarsening.ofB`).  Cross labels are indexed by source positions only, so
  target fibres need no pin and the forward closure is unchanged.  No law of `M` is
  used.
* **Encoding.**  The cross labels at a position are stored in its object label, in
  the level `AugL M` (`aug X cr`).  An `LBCoarsening` is literally a `BCoarsening`
  of the augmented labels, and the seed of the closure is `nonTriv ∪ pin`
  (`nonTriv_aug`).  So `normalizeLB` is `normalizeB` on `aug X cr`, and the
  universal property, terminality criterion and factorisation come from `Bundle`:
  `normalizeLB_universal`, `isTerminalLB_iff`, `LBCoarsening.existsUnique_factor`,
  `closureFam_aug_least`.

The same encoding gives a law-free stage 1 with exact pins for any bundle whose
cross data is indexed by source positions.  For K0 dense 2-diagrams (`Dense`), the
`ZMap` components sit on source singulars and target regulars instead, so `Dense`
keeps its own pins.
-/

@[expose] public section

namespace Diagram.Theory.Normalize

open Diagram.Theory.Shape LInt

variable {M : Level}

/-! ## Cross labels and the augmented level -/

/-- Cross labels of a bundle: one per base arrow and source position. -/
abbrev OBundle.Cross (B : OBundle) (M : Level) : Type :=
  ∀ a : Fin B.na, Pos (B.len (B.src a)) → M.Mor

/-- The augmented level: an object also records the cross labels of the arrows out of
its position (`none` for arrows that do not start in this fibre). -/
abbrev AugL (M : Level) : Level where
  Obj := M.Obj × List (Option M.Mor)
  Mor := M.Mor
  src f := (M.src f, [])
  tgt f := (M.tgt f, [])
  id x := M.id x.1
  comp := M.comp
  ObjOK x := M.ObjOK x.1
  MorOK := M.MorOK

instance [DecidableEq M.Obj] [DecidableEq M.Mor] : DecidableEq (AugL M).Obj :=
  inferInstanceAs (DecidableEq (M.Obj × List (Option M.Mor)))
instance [DecidableEq M.Mor] : DecidableEq (AugL M).Mor := inferInstanceAs (DecidableEq M.Mor)

namespace LInt

variable {k m : ℕ}

/-- Attach cross data to the objects of a labelled interval. -/
def withCross (Y : LInt M k) (C : Pos k → List (Option M.Mor)) : LInt (AugL M) k where
  obj p := (Y.obj p, C p)
  fwd := Y.fwd
  bwd := Y.bwd

/-- Forget the cross data. -/
def stripX (Y : LInt (AugL M) k) : LInt M k where
  obj p := (Y.obj p).1
  fwd := Y.fwd
  bwd := Y.bwd

theorem stripX_withCross (Y : LInt M k) (C : Pos k → List (Option M.Mor)) :
    stripX (withCross Y C) = Y := rfl

theorem stripX_pull (c : Pos k → Pos m) (Y : LInt (AugL M) m) :
    stripX (pull c Y) = pull c (stripX Y) := rfl

theorem pull_withCross (c : Pos k → Pos m) (Y : LInt M m) (C : Pos m → List (Option M.Mor)) :
    pull c (withCross Y C) = withCross (pull c Y) (C ∘ c) := rfl

theorem triv_withCross (Y : LInt M k) (C : Pos k → List (Option M.Mor)) (j : Fin k) :
    (withCross Y C).Triv j ↔
      Y.Triv j ∧ C (rPos j.castSucc) = C (sPos j) ∧ C (rPos j.succ) = C (sPos j) := by
  simp only [Triv, withCross, Prod.mk.injEq]
  tauto

end LInt

namespace OBundle

variable (B : OBundle)

/-- The cross labels of the arrows out of position `p` of fibre `b`, indexed by arrow. -/
def crossAt (cr : B.Cross M) (b : Fin B.n) (p : Pos (B.len b)) : List (Option M.Mor) :=
  List.ofFn fun a : Fin B.na =>
    if h : B.src a = b then some (cr a (Fin.cast (by rw [h]) p)) else none

/-- **The augmented labels**: fibre labels with the outgoing cross labels on objects. -/
def aug (X : B.Labels M) (cr : B.Cross M) : B.Labels (AugL M) :=
  fun b => (X b).withCross (B.crossAt cr b)

variable {B}

theorem crossAt_eq_iff (cr : B.Cross M) {b : Fin B.n} (p q : Pos (B.len b)) :
    B.crossAt cr b p = B.crossAt cr b q ↔
      ∀ a (h : B.src a = b), cr a (Fin.cast (by rw [h]) p) = cr a (Fin.cast (by rw [h]) q) := by
  constructor
  · intro e a h
    have := congrArg (fun l => l[a.val]?) e
    simp only [crossAt, List.getElem?_ofFn, a.isLt] at this
    simpa [h] using this
  · intro H
    unfold crossAt
    congr 1
    funext a
    by_cases h : B.src a = b
    · simp only [h, ↓reduceDIte, H a h]
    · simp only [h, ↓reduceDIte]

/-- The entry of `crossAt` for an arrow out of the fibre. -/
theorem crossAt_get (cr : B.Cross M) (a : Fin B.na) (p : Pos (B.len (B.src a))) :
    (B.crossAt cr (B.src a) p)[a.val]? = some (some (cr a p)) := by
  simp [crossAt, a.isLt]

variable [DecidableEq M.Obj] [DecidableEq M.Mor]

variable (B) in
/-- **Pins**: the source singulars whose deletion would identify different cross labels
of some outgoing arrow. -/
def pin (cr : B.Cross M) (b : Fin B.n) (j : Fin (B.len b)) : Bool :=
  !decide (B.crossAt cr b (rPos j.castSucc) = B.crossAt cr b (sPos j) ∧
    B.crossAt cr b (rPos j.succ) = B.crossAt cr b (sPos j))

/-- The seed of the closure for augmented labels is `nonTriv ∪ pin`. -/
theorem nonTriv_aug (X : B.Labels M) (cr : B.Cross M) (b : Fin B.n) (j : Fin (B.len b)) :
    nonTriv (B.aug X cr b) j = (nonTriv (X b) j || B.pin cr b j) := by
  apply Bool.eq_iff_iff.mpr
  simp only [nonTriv_eq_true, aug, triv_withCross, pin, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not]
  tauto

omit [DecidableEq M.Obj] [DecidableEq M.Mor] in
/-- Unpinned singulars have equal cross labels at `r_j`, `s_j`, `r_{j+1}`, arrow by arrow. -/
theorem cross_eq_of_crossAt (cr : B.Cross M) (a : Fin B.na) (j : Fin (B.len (B.src a)))
    (h1 : B.crossAt cr (B.src a) (rPos j.castSucc) = B.crossAt cr (B.src a) (sPos j))
    (h2 : B.crossAt cr (B.src a) (rPos j.succ) = B.crossAt cr (B.src a) (sPos j)) :
    cr a (rPos j.castSucc) = cr a (sPos j) ∧ cr a (rPos j.succ) = cr a (sPos j) :=
  ⟨(crossAt_eq_iff cr _ _).mp h1 a rfl, (crossAt_eq_iff cr _ _).mp h2 a rfl⟩

omit [DecidableEq M.Obj] in
theorem pin_eq_false_iff (cr : B.Cross M) (b : Fin B.n) (j : Fin (B.len b)) :
    B.pin cr b j = false ↔
      B.crossAt cr b (rPos j.castSucc) = B.crossAt cr b (sPos j) ∧
        B.crossAt cr b (rPos j.succ) = B.crossAt cr b (sPos j) := by
  simp [pin]

end OBundle

/-! ## Coarsenings of bundles with cross labels -/

/-- **A labelled coarsening of a bundle with cross labels** over a fixed base: a
coarsening of the augmented labels, i.e. fibrewise labelled coarsenings, forward
closed, pulling back fibre labels and cross labels strictly. -/
abbrev LBCoarsening (B : OBundle) (X : B.Labels M) (cr : B.Cross M) : Type :=
  BCoarsening B (B.aug X cr)

namespace LBCoarsening

variable {B : OBundle} {X : B.Labels M} {cr : B.Cross M}

/-- The fibrewise labelled coarsening of the fibre labels. -/
def fibL (r : LBCoarsening B X cr) (b : Fin B.n) : LCoarsening (X b) where
  m := (r.fib b).m
  map := (r.fib b).map
  tgt := stripX (r.fib b).tgt
  isCoarsening := (r.fib b).isCoarsening
  pull_eq := by rw [← stripX_pull, (r.fib b).pull_eq]; rfl

/-- The underlying coarsening of the bundle with its fibre labels. -/
def toB (r : LBCoarsening B X cr) : BCoarsening B X := ⟨r.fibL, r.closed⟩

theorem ret_toB (r : LBCoarsening B X cr) : r.toB.ret = r.ret := rfl

/-- The coarse cross labels, read off the coarse augmented objects. -/
def coarseCross (r : LBCoarsening B X cr) (a : Fin B.na) (y : Pos (r.fib (B.src a)).m) : M.Mor :=
  match ((r.fib (B.src a)).tgt.obj y).2[a.val]? with
  | some (some f) => f
  | _ => M.id ((r.fib (B.src a)).tgt.obj y).1

/-- **Strict pullback of the cross labels.** -/
theorem coarseCross_map (r : LBCoarsening B X cr) (a : Fin B.na) (x : Pos (B.len (B.src a))) :
    r.coarseCross a ((r.fib (B.src a)).map x) = cr a x := by
  have e : (r.fib (B.src a)).tgt.obj ((r.fib (B.src a)).map x) = (B.aug X cr (B.src a)).obj x :=
    congrArg (fun Z => Z.obj x) (r.fib (B.src a)).pull_eq
  unfold coarseCross
  rw [e]
  simp only [OBundle.aug, withCross, B.crossAt_get cr a x]

/-- **Necessity of the pins**: a deleted singular has equal cross labels at `r_j`,
`s_j`, `r_{j+1}` for every outgoing arrow. -/
theorem cross_eq_of_deleted (r : LBCoarsening B X cr) (a : Fin B.na) {j : Fin (B.len (B.src a))}
    (hj : r.ret (B.src a) j = false) :
    cr a (rPos j.castSucc) = cr a (sPos j) ∧ cr a (rPos j.succ) = cr a (sPos j) := by
  obtain ⟨h1, h2⟩ := deleted_vals (r.fib (B.src a)).isCoarsening hj
  rw [← r.coarseCross_map a, ← r.coarseCross_map a (sPos j), ← r.coarseCross_map a, h1, h2]
  exact ⟨rfl, rfl⟩

/-- **Sufficiency of the pins**: a coarsening of the fibre labels that deletes only
unpinned singulars is a coarsening with cross labels (the cross labels descend). -/
def ofB (q : BCoarsening B X)
    (hp : ∀ b j, q.ret b j = false →
      B.crossAt cr b (rPos j.castSucc) = B.crossAt cr b (sPos j) ∧
        B.crossAt cr b (rPos j.succ) = B.crossAt cr b (sPos j)) :
    LBCoarsening B X cr where
  fib b :=
    { m := (q.fib b).m
      map := (q.fib b).map
      tgt := (q.fib b).tgt.withCross fun y => B.crossAt cr b (sec (q.fib b).map y)
      isCoarsening := (q.fib b).isCoarsening
      pull_eq := by
        have H : ∀ j, ret (q.fib b).map j = false → (B.aug X cr b).Triv j := by
          intro j hj
          refine (triv_withCross _ _ j).mpr ⟨?_, hp b j hj⟩
          have := triv_pull (q.fib b).isCoarsening (q.fib b).tgt hj
          rwa [(q.fib b).pull_eq] at this
        rw [pull_withCross, (q.fib b).pull_eq]
        show (X b).withCross _ = (X b).withCross _
        congr 1
        funext x
        have := obj_const (q.fib b).isCoarsening H
          (sec_spec (q.fib b).isCoarsening.surj ((q.fib b).map x))
        exact congrArg Prod.snd this }
  closed := q.closed

theorem ret_ofB (q : BCoarsening B X) (hp) : (ofB (cr := cr) q hp).ret = q.ret := rfl

theorem toB_ofB (q : BCoarsening B X) (hp) : (ofB (cr := cr) q hp).toB = q := rfl

/-- **Exactness of the pins**: a coarsening of the fibre labels lifts to the cross
labels iff it deletes no pinned singular. -/
theorem exists_ofB_iff [DecidableEq M.Obj] [DecidableEq M.Mor] (q : BCoarsening B X) :
    (∃ r : LBCoarsening B X cr, r.toB = q) ↔ ∀ b j, q.ret b j = false → B.pin cr b j = false := by
  constructor
  · rintro ⟨r, rfl⟩ b j hj
    rw [OBundle.pin_eq_false_iff]
    obtain ⟨-, h⟩ := (triv_withCross _ _ j).mp (by
      have := triv_pull (r.fib b).isCoarsening (r.fib b).tgt hj
      rwa [(r.fib b).pull_eq] at this)
    exact h
  · intro h
    exact ⟨ofB q fun b j hj => (OBundle.pin_eq_false_iff cr b j).mp (h b j hj), rfl⟩

end LBCoarsening

/-! ## The normaliser -/

section
variable [DecidableEq M.Obj] [DecidableEq M.Mor] {B : OBundle} {X : B.Labels M} {cr : B.Cross M}

/-- **N2 over a base, with cross labels**: retain the forward closure of the
nontrivially labelled and the pinned singulars. -/
def normalizeLB (B : OBundle) (X : B.Labels M) (cr : B.Cross M) : LBCoarsening B X cr :=
  normalizeB B (B.aug X cr)

theorem ret_normalizeLB (B : OBundle) (X : B.Labels M) (cr : B.Cross M) :
    (normalizeLB B X cr).ret = B.closureFam (B.aug X cr) := ret_normalizeB _ _

/-- The retained family of a coarsening with cross labels is feasible: forward closed
and containing the nontrivially labelled and the pinned singulars. -/
theorem retFamily_feasibleLB (r : LBCoarsening B X cr) :
    B.ForwardClosed r.ret ∧ ∀ b j, (nonTriv (X b) j || B.pin cr b j) = true → r.ret b j = true := by
  obtain ⟨h1, h2⟩ := retFamily_feasible r
  exact ⟨h1, fun b j h => h2 b j (by rw [OBundle.nonTriv_aug]; exact h)⟩

/-- **Every feasible family contains the closure.** -/
theorem closureFam_aug_least (R : ∀ b, Fin (B.len b) → Bool) (hR : B.ForwardClosed R)
    (hs : ∀ b j, (nonTriv (X b) j || B.pin cr b j) = true → R b j = true) (b : Fin B.n)
    (j : Fin (B.len b)) (h : B.closureFam (B.aug X cr) b j = true) : R b j = true :=
  B.closureFam_least _ R hR (fun b j h => hs b j (by rw [← OBundle.nonTriv_aug]; exact h)) b j h

/-- The closure is feasible. -/
theorem closureFam_aug_feasible :
    B.ForwardClosed (B.closureFam (B.aug X cr)) ∧
      ∀ b j, (nonTriv (X b) j || B.pin cr b j) = true → B.closureFam (B.aug X cr) b j = true :=
  ⟨B.closureFam_closed _, fun b j h => B.nonTriv_le_closureFam _ b j (by
    rw [OBundle.nonTriv_aug]; exact h)⟩

/-- **Universal property over a fixed base, with cross labels**: every coarsening with
cross labels factors uniquely through `normalizeLB` by a fibrewise labelled
coarsening of the augmented labels (so fibre and cross labels are preserved). -/
theorem normalizeLB_universal (B : OBundle) (X : B.Labels M) (cr : B.Cross M) :
    (normalizeLB B X cr).IsTerminal := normalizeB_universal _ _

/-- A coarsening with cross labels is terminal iff it retains exactly the closure. -/
theorem isTerminalLB_iff (q : LBCoarsening B X cr) :
    q.IsTerminal ↔ q.ret = B.closureFam (B.aug X cr) := isTerminalB_iff q

omit [DecidableEq M.Obj] [DecidableEq M.Mor] in
/-- If `r` retains everything `q` retains, `q` factors uniquely through `r`. -/
theorem LBCoarsening.existsUnique_factor (r q : LBCoarsening B X cr)
    (hsub : ∀ b j, q.ret b j = true → r.ret b j = true) : ∃! h, BFactor r q h :=
  BCoarsening.existsUnique_factor r q hsub

omit [DecidableEq M.Obj] [DecidableEq M.Mor] in
/-- Coarsenings with cross labels are determined by their retained families. -/
theorem LBCoarsening.eq_of_ret (q q' : LBCoarsening B X cr) (h : q.ret = q'.ret) : q = q' :=
  BCoarsening.eq_of_ret q q' h

/-- Without cross arrows there are no pins: the closure is the one of `normalizeB`. -/
theorem closureFam_aug_of_na_eq_zero (h : B.na = 0) :
    B.closureFam (B.aug X cr) = fun b => nonTriv (X b) := by
  rw [closureFam_of_na_eq_zero h]
  funext b j
  rw [OBundle.nonTriv_aug]
  have : B.pin cr b j = false := by
    rw [OBundle.pin_eq_false_iff]
    have e : ∀ p, B.crossAt cr b p = [] := fun p => by
      simp only [OBundle.crossAt, List.ofFn_eq_nil_iff, h]
    simp only [e, and_self]
  simp only [this, Bool.or_false]

end

end Diagram.Theory.Normalize
