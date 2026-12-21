module

public import Diagram.Theory.Normalize.Interval
public import Diagram.Theory.Normalize.Closure

/-!
# Diagram.Theory.Normalize.Bundle — strict normalisation over a fixed base

PLAN §7.2 N2 "over a base", §4C Layer 3.1 (one stage).

An **open 1-truss bundle over a finite base**, in *singular-function form*
(`OBundle`): fibres `Pos (len b)` over base points `b : Fin n`, and for each
generating base arrow `a : src a → tgt a` the singular function of its open
bordism, `sing a : Fin (len (src a)) → Fin (len (tgt a))` (open bordisms are
determined by their singular functions; Wei, Transfer `openBordEquiv`).  The
forward action goes from the generic to the special fibre, as for the singular
map of an HRV zigzag map.  Fibres carry strict labels `X b : LInt L (len b)`.

A **coarsening of the bundle** (`BCoarsening`) is a labelled coarsening of every
fibre such that the retained family is **forward closed**: a retained singular is
sent to a retained singular.  (This is the singular-function form of a
base-preserving fibrewise coarsening, Transfer Prop. 2.26/2.31; the coarse
bundle's singular functions are then determined, `BCoarsening.bundle`, and every
fibrewise factorisation between coarsenings commutes with them,
`BCoarsening.factor_commutes`.)  Cross-fibre labels are not modelled, which is
exact for thin (poset) labels, where the label of an arrow is determined by its
endpoints.

Results:

* `retFamily_feasible`: the retained family of any labelled coarsening is
  *feasible*: forward closed and containing the nontrivially labelled singulars.
* `closureFam`: the least feasible family, computed by the Lean/Std
  `Diagram.Core.Normalize.forwardClosure` with fuel the number of unmarked
  pairs; `closureFam_feasible` and `closureFam_least` ("every feasible family
  contains the closure and the closure is feasible").
* `normalizeB`: the quotient retaining the closure; `normalizeB_universal`: for
  every labelled bundle coarsening `r` there is a unique fibrewise labelled
  coarsening `h` with `h ∘ r = q`; `isTerminalB_iff`: a coarsening is terminal iff
  it retains exactly the closure.
* Essential identities: a trivially labelled singular is retained exactly when a
  nontrivial one propagates into it (tests in `Tests/Normalize/Bundle.lean`).
-/

@[expose] public section

namespace Diagram.Theory.Normalize

open Diagram.Theory.Shape Diagram.Core.Normalize LInt

/-- An open 1-truss bundle over a finite base, in singular-function form. -/
structure OBundle where
  n : ℕ
  len : Fin n → ℕ
  na : ℕ
  src : Fin na → Fin n
  tgt : Fin na → Fin n
  sing : (a : Fin na) → Fin (len (src a)) → Fin (len (tgt a))

/-- The image singular of a retained singular. -/
def rIdx {k m : ℕ} (c : Pos k → Pos m) (j : Fin k) (h : ret c j = true) : Fin m :=
  sIdx (c (sPos j)) (ret_iff.mp h)

theorem sPos_rIdx {k m : ℕ} (c : Pos k → Pos m) (j : Fin k) (h : ret c j = true) :
    sPos (rIdx c j h) = c (sPos j) := sPos_sIdx _ _

theorem rIdx_comp {k m n : ℕ} {c : Pos k → Pos m} {d : Pos m → Pos n} (hd : IsCoarsening d)
    {j : Fin k} (h : ret (d ∘ c) j = true) :
    ∃ h1 : ret c j = true, ∃ h2 : ret d (rIdx c j h1) = true,
      rIdx (d ∘ c) j h = rIdx d (rIdx c j h1) h2 := by
  obtain ⟨h1, h2⟩ := (ret_comp hd j).mp h
  refine ⟨h1, h2, ?_⟩
  apply Fin.ext
  simp only [rIdx, sIdx_val, Function.comp, sPos_sIdx]

/-- Every singular of the target is the image of a retained singular. -/
theorem exists_rIdx {k m : ℕ} {c : Pos k → Pos m} (hc : IsCoarsening c) (j' : Fin m) :
    ∃ j h, rIdx c j h = j' := by
  obtain ⟨x, hx⟩ := hc.surj (sPos j')
  have hodd : (c x).val % 2 = 1 := by rw [hx]; simp only [sPos_val]; omega
  have hxo := hc.odd_preimage hodd
  refine ⟨sIdx x hxo, ret_iff.mpr (by rw [sPos_sIdx]; exact hodd), ?_⟩
  apply Fin.ext
  simp only [rIdx, sIdx_val, sPos_sIdx, hx, sPos_val]
  omega

variable {L : Level}

namespace OBundle

variable (B : OBundle)

/-- A strict fibrewise labelling. -/
abbrev Labels (L : Level) := ∀ b : Fin B.n, LInt L (B.len b)

/-- Forward closed families of singulars. -/
def ForwardClosed (R : ∀ b, Fin (B.len b) → Bool) : Prop :=
  ∀ a j, R (B.src a) j = true → R (B.tgt a) (B.sing a j) = true

end OBundle

/-- A labelled coarsening of a bundle over a fixed base. -/
structure BCoarsening (B : OBundle) (X : B.Labels L) where
  fib : ∀ b, LCoarsening (X b)
  closed : B.ForwardClosed fun b => ret (fib b).map

namespace BCoarsening

variable {B : OBundle} {X : B.Labels L}

/-- The retained family. -/
def ret (r : BCoarsening B X) (b : Fin B.n) : Fin (B.len b) → Bool := Normalize.ret (r.fib b).map

/-- A retained singular of the target fibre, pulled back along the section. -/
def back (r : BCoarsening B X) (b : Fin B.n) (j' : Fin (r.fib b).m) : Fin (B.len b) :=
  sIdx (sec (r.fib b).map (sPos j')) ((r.fib b).isCoarsening.odd_preimage (by
    rw [sec_spec (r.fib b).isCoarsening.surj]; simp only [sPos_val]; omega))

theorem ret_back (r : BCoarsening B X) (b : Fin B.n) (j' : Fin (r.fib b).m) :
    Normalize.ret (r.fib b).map (r.back b j') = true := by
  rw [ret_iff, back, sPos_sIdx, sec_spec (r.fib b).isCoarsening.surj]; simp only [sPos_val]; omega

theorem rIdx_back (r : BCoarsening B X) (b : Fin B.n) (j' : Fin (r.fib b).m) :
    rIdx (r.fib b).map (r.back b j') (r.ret_back b j') = j' := by
  apply Fin.ext
  simp only [rIdx, sIdx_val, back, sPos_sIdx, sec_spec (r.fib b).isCoarsening.surj, sPos_val]
  omega

/-- The singular functions of the coarse bundle. -/
def coarseSing (r : BCoarsening B X) (a : Fin B.na) (j' : Fin (r.fib (B.src a)).m) :
    Fin (r.fib (B.tgt a)).m :=
  rIdx _ (B.sing a (r.back _ j')) (r.closed a _ (r.ret_back _ j'))

/-- The coarse bundle. -/
def bundle (r : BCoarsening B X) : OBundle where
  n := B.n
  len b := (r.fib b).m
  na := B.na
  src := B.src
  tgt := B.tgt
  sing := r.coarseSing

/-- The coarse singular functions are the descended ones. -/
theorem coarseSing_rIdx (r : BCoarsening B X) (a : Fin B.na) (j : Fin (B.len (B.src a)))
    (hj : Normalize.ret (r.fib (B.src a)).map j = true) :
    r.coarseSing a (rIdx _ j hj) = rIdx _ (B.sing a j) (r.closed a j hj) := by
  have e' : r.back _ (rIdx _ j hj) = j := by
    have := (r.fib _).isCoarsening.sing_inj (j := j) (j' := r.back _ (rIdx _ j hj)) hj (by
      rw [← sPos_rIdx _ j hj, ← sPos_rIdx _ (r.back _ (rIdx _ j hj)) (r.ret_back _ _), r.rIdx_back])
    exact this.symm
  have e'' : r.back _ (sIdx ((r.fib _).map (sPos j)) (ret_iff.mp hj)) = j := e'
  unfold coarseSing
  apply Fin.ext
  simp only [rIdx, sIdx_val, e'']

end BCoarsening

/-! ## Terminality -/

section
variable {B : OBundle} {X : B.Labels L}

/-- Fibrewise labelled factorisations `r → q`. -/
def BFactor (r q : BCoarsening B X) (h : ∀ b, Pos (r.fib b).m → Pos (q.fib b).m) : Prop :=
  ∀ b, IsCoarsening (h b) ∧ h b ∘ (r.fib b).map = (q.fib b).map ∧ pull (h b) (q.fib b).tgt = (r.fib b).tgt

/-- Terminality among labelled coarsenings of the bundle. -/
def BCoarsening.IsTerminal (q : BCoarsening B X) : Prop :=
  ∀ r : BCoarsening B X, ∃! h, BFactor r q h

/-- A fibrewise factorisation commutes with the coarse singular functions: it is
a map of the coarse bundles. -/
theorem BCoarsening.factor_commutes {r q : BCoarsening B X} {h : ∀ b, Pos (r.fib b).m → Pos (q.fib b).m}
    (hf : BFactor r q h) (a : Fin B.na) (j' : Fin (r.fib (B.src a)).m)
    (hj' : Normalize.ret (h (B.src a)) j' = true) :
    ∃ h2 : Normalize.ret (h (B.tgt a)) (r.coarseSing a j') = true,
      q.coarseSing a (rIdx _ j' hj') = rIdx _ (r.coarseSing a j') h2 := by
  obtain ⟨hc, e, -⟩ := hf (B.src a)
  obtain ⟨hc', e', -⟩ := hf (B.tgt a)
  obtain ⟨j, hj, rfl⟩ := exists_rIdx (r.fib (B.src a)).isCoarsening j'
  -- `j` is retained by `q`
  have hq : Normalize.ret (q.fib (B.src a)).map j = true := by
    rw [← e]; exact (ret_comp hc j).mpr ⟨hj, hj'⟩
  have hq' : Normalize.ret (q.fib (B.tgt a)).map (B.sing a j) = true := q.closed a j hq
  rw [← e'] at hq'
  obtain ⟨h1, h2, e2⟩ := rIdx_comp hc' hq'
  rw [r.coarseSing_rIdx a j hj]
  refine ⟨h2, ?_⟩
  calc q.coarseSing a (rIdx _ (rIdx _ j hj) hj')
      = q.coarseSing a (rIdx _ j hq) := by
        congr 1; apply Fin.ext; simp only [rIdx, sIdx_val, sPos_sIdx]; rw [← e]; rfl
    _ = rIdx _ (B.sing a j) (q.closed a j hq) := q.coarseSing_rIdx a j hq
    _ = rIdx _ (rIdx _ (B.sing a j) h1) h2 := by
        apply Fin.ext; simp only [rIdx, sIdx_val, sPos_sIdx]; rw [← e']; rfl

/-- The retained family of a labelled bundle coarsening is feasible. -/
theorem retFamily_feasible [DecidableEq L.Obj] [DecidableEq L.Mor] (r : BCoarsening B X) :
    B.ForwardClosed r.ret ∧ ∀ b j, nonTriv (X b) j = true → r.ret b j = true :=
  ⟨r.closed, fun b j h => (r.fib b).nonTriv_le j h⟩

/-- If `r` retains everything `q` retains, `q` factors uniquely through `r`. -/
theorem BCoarsening.existsUnique_factor (r q : BCoarsening B X)
    (hsub : ∀ b j, q.ret b j = true → r.ret b j = true) : ∃! h, BFactor r q h := by
  choose h hh hu using fun b => (r.fib b).existsUnique_factor (q.fib b) (hsub b)
  exact ⟨h, hh, fun h' hh' => funext fun b => hu b _ (hh' b)⟩

/-- Coarsenings factoring through each other have the same retained family. -/
theorem BCoarsening.ret_eq_of_factors {q q' : BCoarsening B X} {h h'}
    (hf : BFactor q' q h) (hf' : BFactor q q' h') : q.ret = q'.ret := by
  funext b j
  obtain ⟨hh, e, ep⟩ := hf b
  obtain ⟨hh', -, -⟩ := hf' b
  obtain ⟨-, hv, -⟩ := LCoarsening.agree_of_factors hh e ep hh'
  simp only [BCoarsening.ret, Normalize.ret, hv]

end

/-! ## The closure, computed by the Lean/Std algorithm -/

namespace OBundle

variable (B : OBundle)

/-- Width of the node encoding `(b, j) ↦ b * W + j`. -/
def W : ℕ := ((List.finRange B.n).map B.len).sum + 1

theorem le_sum_of_mem' : ∀ {l : List ℕ} {x : ℕ}, x ∈ l → x ≤ l.sum
  | _ :: _, _, .head _ => by simp
  | y :: l, x, .tail _ h => by have := le_sum_of_mem' h; simp only [List.sum_cons]; omega

theorem len_lt_W (b : Fin B.n) : B.len b < B.W := by
  unfold W
  have : B.len b ≤ ((List.finRange B.n).map B.len).sum :=
    le_sum_of_mem' (List.mem_map.mpr ⟨b, List.mem_finRange b, rfl⟩)
  omega

/-- Node encoding. -/
def node (b : Fin B.n) (j : Fin (B.len b)) : ℕ := b.val * B.W + j.val

theorem node_div (b : Fin B.n) (j : Fin (B.len b)) : B.node b j / B.W = b.val := by
  have := B.len_lt_W b
  unfold node
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega)]
  omega

theorem node_mod (b : Fin B.n) (j : Fin (B.len b)) : B.node b j % B.W = j.val := by
  have := B.len_lt_W b
  unfold node
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

theorem node_lt (b : Fin B.n) (j : Fin (B.len b)) : B.node b j < B.n * B.W := by
  have := B.len_lt_W b
  unfold node
  have : (b.val + 1) * B.W ≤ B.n * B.W := Nat.mul_le_mul_right _ b.isLt
  rw [Nat.add_mul, Nat.one_mul] at this
  omega

/-- The forward actions as edges between encoded nodes. -/
def edges : List (ℕ × ℕ) :=
  (List.finRange B.na).flatMap fun a =>
    (List.finRange (B.len (B.src a))).map fun j => (B.node (B.src a) j, B.node (B.tgt a) (B.sing a j))

/-- Decode a node into a family value. -/
def decodeFam (R : ∀ b, Fin (B.len b) → Bool) (i : ℕ) : Bool :=
  if h : i / B.W < B.n then
    if h' : i % B.W < B.len ⟨i / B.W, h⟩ then R ⟨i / B.W, h⟩ ⟨i % B.W, h'⟩ else false
  else false

theorem decodeFam_node (R : ∀ b, Fin (B.len b) → Bool) (b : Fin B.n) (j : Fin (B.len b)) :
    B.decodeFam R (B.node b j) = R b j := by
  have h1 := B.node_div b j
  have h2 := B.node_mod b j
  have key : ∀ (b' : Fin B.n) (j' : Fin (B.len b')), b'.val = b.val → j'.val = j.val →
      R b' j' = R b j := by
    intro b' j' hb hj
    obtain rfl : b' = b := Fin.ext hb
    obtain rfl : j' = j := Fin.ext hj
    rfl
  unfold decodeFam
  split
  · split
    · exact key _ _ h1 h2
    · rename_i h
      exact absurd (by simp only [h1, h2]; exact j.isLt) h
  · rename_i h
    exact absurd (by rw [h1]; exact b.isLt) h

variable [DecidableEq L.Obj] [DecidableEq L.Mor] (X : B.Labels L)

/-- The seed: the nontrivially labelled singulars, as marks. -/
def seed : List Bool :=
  List.ofFn fun i : Fin (B.n * B.W) => B.decodeFam (fun b => nonTriv (X b)) i.val

/-- **The closure**: least feasible family. -/
def closureFam (b : Fin B.n) (j : Fin (B.len b)) : Bool :=
  mark (forwardClosure B.edges (B.seed X)) (B.node b j)

theorem mark_seed (i : ℕ) : mark (B.seed X) i = true → B.decodeFam (fun b => nonTriv (X b)) i = true := by
  intro h
  have hi := mark_lt h
  simp only [seed, List.length_ofFn] at hi
  unfold mark at h
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [seed]; exact hi)] at h
  simpa [seed] using h

theorem seed_node (b : Fin B.n) (j : Fin (B.len b)) :
    mark (B.seed X) (B.node b j) = nonTriv (X b) j := by
  have hlt := B.node_lt b j
  unfold mark
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [seed]; exact hlt)]
  simp only [seed, List.getElem_ofFn, Option.getD_some]
  exact B.decodeFam_node _ b j

theorem nonTriv_le_closureFam (b : Fin B.n) (j : Fin (B.len b)) (h : nonTriv (X b) j = true) :
    B.closureFam X b j = true :=
  le_forwardClosure _ (by rw [seed_node]; exact h)

theorem closureFam_closed : B.ForwardClosed (B.closureFam X) := by
  intro a j h
  have he : (B.node (B.src a) j, B.node (B.tgt a) (B.sing a j)) ∈ B.edges := by
    simp only [edges, List.mem_flatMap, List.mem_finRange, List.mem_map, true_and]
    exact ⟨a, j, rfl⟩
  exact forwardClosure_closed _ _ he (by simp [seed]; exact B.node_lt _ _) h

/-- **Every feasible family contains the closure.** -/
theorem closureFam_least (R : ∀ b, Fin (B.len b) → Bool) (hR : B.ForwardClosed R)
    (hs : ∀ b j, nonTriv (X b) j = true → R b j = true) (b : Fin B.n) (j : Fin (B.len b))
    (h : B.closureFam X b j = true) : R b j = true := by
  have := forwardClosure_least B.edges (B.seed X) (B.decodeFam R) (fun i hi => ?_) (fun e he h1 => ?_) h
  · rwa [decodeFam_node] at this
  · have h2 := B.mark_seed X i hi
    unfold decodeFam at h2 ⊢
    split at h2
    · split at h2
      · rename_i h3 h4
        simp only [h3, h4, dite_true]
        exact hs _ _ h2
      · cases h2
    · cases h2
  · simp only [edges, List.mem_flatMap, List.mem_finRange, List.mem_map, true_and] at he
    obtain ⟨a, j, rfl⟩ := he
    simp only [decodeFam_node] at h1 ⊢
    exact hR a j h1

theorem closureFam_feasible :
    B.ForwardClosed (B.closureFam X) ∧ ∀ b j, nonTriv (X b) j = true → B.closureFam X b j = true :=
  ⟨B.closureFam_closed X, B.nonTriv_le_closureFam X⟩

end OBundle

/-! ## The normaliser over a fixed base -/

section
variable [DecidableEq L.Obj] [DecidableEq L.Mor] {B : OBundle} {X : B.Labels L}

/-- The labelled coarsening of an interval retaining a family containing the
nontrivial singulars. -/
def LCoarsening.ofFamily {k : ℕ} (Y : LInt L k) (R : Fin k → Bool)
    (hR : ∀ j, nonTriv Y j = true → R j = true) : LCoarsening Y where
  m := numRet R
  map := ofBits R
  tgt := descend (ofBits R) Y
  isCoarsening := isCoarsening_ofBits R
  pull_eq := pull_descend (isCoarsening_ofBits R) fun j hj => by
    rw [ret_ofBits] at hj
    by_contra ht
    exact absurd (hR j (nonTriv_eq_true.mpr ht)) (by simp [hj])

/-- **N2 over a base**: retain the forward closure of the nontrivial singulars. -/
def normalizeB (B : OBundle) (X : B.Labels L) : BCoarsening B X where
  fib b := LCoarsening.ofFamily (X b) (B.closureFam X b) (B.nonTriv_le_closureFam X b)
  closed := by
    intro a j h
    simp only [LCoarsening.ofFamily, ret_ofBits] at h ⊢
    exact B.closureFam_closed X a j h

/-- `normalizeB` with the forward closure computed once: `B.closureFam X b` reads it by index,
and the partial application would recompute it for every singular in compiled code.  The
compiler uses this form (`normalizeB_eq_fast`). -/
def normalizeBFast (B : OBundle) (X : B.Labels L) : BCoarsening B X :=
  let m := forwardClosure B.edges (B.seed X)
  { fib b := LCoarsening.ofFamily (X b) (fun j => mark m (B.node b j)) (B.nonTriv_le_closureFam X b)
    closed := (normalizeB B X).closed }

@[csimp] theorem normalizeB_eq_fast : @normalizeB = @normalizeBFast := rfl

theorem ret_normalizeB (B : OBundle) (X : B.Labels L) : (normalizeB B X).ret = B.closureFam X := by
  funext b j; simp [BCoarsening.ret, normalizeB, LCoarsening.ofFamily, ret_ofBits]

/-- **Universal property over a fixed base.** -/
theorem normalizeB_universal (B : OBundle) (X : B.Labels L) : (normalizeB B X).IsTerminal := by
  intro r
  apply r.existsUnique_factor
  intro b j h
  rw [ret_normalizeB] at h
  obtain ⟨hc, hs⟩ := retFamily_feasible r
  exact B.closureFam_least X r.ret hc hs b j h

/-- A bundle coarsening is terminal iff it retains exactly the closure. -/
theorem isTerminalB_iff (q : BCoarsening B X) : q.IsTerminal ↔ q.ret = B.closureFam X := by
  constructor
  · intro hq
    obtain ⟨h, hf, -⟩ := hq (normalizeB B X)
    obtain ⟨h', hf', -⟩ := normalizeB_universal B X q
    rw [← ret_normalizeB B X]
    exact BCoarsening.ret_eq_of_factors hf hf'
  · intro hq r
    apply r.existsUnique_factor
    intro b j h
    rw [hq] at h
    obtain ⟨hc, hs⟩ := retFamily_feasible r
    exact B.closureFam_least X r.ret hc hs b j h

/-- Over a discrete base (no arrows) the closure is the fibrewise seed: bundle
normalisation is fibrewise single-interval normalisation. -/
theorem closureFam_of_na_eq_zero (h : B.na = 0) : B.closureFam X = fun b => nonTriv (X b) := by
  funext b j
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro hc
    exact B.closureFam_least X (fun b => nonTriv (X b)) (fun a => absurd a.isLt (by omega))
      (fun _ _ h => h) b j hc
  · exact B.nonTriv_le_closureFam X b j

end

end Diagram.Theory.Normalize
