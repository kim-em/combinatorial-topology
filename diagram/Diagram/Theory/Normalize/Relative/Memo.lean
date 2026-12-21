module

public import Diagram.Theory.Normalize.Relative.Least

/-!
# Memoised relative normalisation

`NormOps.normZ` is the specification-friendly form of the construction.  The recursive
normalisations `dR i`, `dS h` and the legs of `P` sit inside closures, so every
access recomputes them, and the computation is exponential in the dimension.
`NormOps.normZM` computes each recursive normalisation once and stores it in a
`Vector`; then `assemble` builds the output from the stored values.

`normZM_eq : O.normZM T S = O.normZ T S`, so `NormOps.iterM` (memoised in every
dimension) equals `NormOps.iter` (`iterM_eq`), and `relNormFast = relNorm`.  All
correctness theorems therefore apply to the fast version.  The kernel-checked tests
use `relNorm`, because `Vector.ofFn` does not reduce well in the kernel.

`NormOps.normZL` is the same memoisation through lists (`tab`), which the kernel reduces
well: every index reaches the same stored value, so each recursive normalisation is computed
once per call.  `normZL_eq`, `iterL_eq` and `relNormL_eq` relate it to the specification.
`Diagram.Typing.nfF` uses it for the kernel-checked benchmarks (`decide +kernel`).

The memo is per call, keyed by the target and the entire sink (PLAN §7.2 N3 step 4).
Nothing is cached across calls.
-/

@[expose] public section

namespace Diagram.Theory.Normalize.Relative

open Diagram.Theory.Shape

variable {L : Level}

namespace NormOps

variable (O : NormOps L) (T : Zigzag L) (S : List (ZMap L))

/-- Steps 3–5 of the construction from given regular and singular slices and legs. -/
def assemble (dR' : Fin (T.len + 1) → L.Mor) (dS' : Fin T.len → L.Mor) (fw bw : Fin T.len → L.Mor) :
    ZMap L :=
  let P' : Zigzag L := ⟨T.len, fun i => L.src (dR' i), fun h => L.src (dS' h), fw, bw⟩
  let kept' := (List.finRange T.len).filter
    (fun h => !(O.isUnit (fw h) && O.isUnit (bw h)) || hitBy S h.val)
  ⟨P'.restrict (fun k : Fin kept'.length => kept'.get k) O.inv, T, fun k => kept'.get k,
    fun i => regDual (fun k : Fin kept'.length => kept'.get k) i,
    fun k => L.comp (L.id (P'.sing (kept'.get k))) (dS' (kept'.get k)),
    fun i => L.comp (chain P' (fun k : Fin kept'.length => kept'.get k) O.inv i) (dR' i)⟩

theorem normZ_eq_assemble :
    O.normZ T S = O.assemble T S (O.dR T S) (O.dS T S) (O.P T S).fwd (O.P T S).bwd :=
  normZ_eq T S

/-- The memoised construction. -/
def normZM : ZMap L :=
  let dRv := Vector.ofFn (O.dR T S)
  let dR' : Fin (T.len + 1) → L.Mor := fun i => dRv[i]
  let lA : Fin T.len → L.Mor := fun h => L.comp (dR' h.castSucc) (T.fwd h)
  let lB : Fin T.len → L.Mor := fun h => L.comp (dR' h.succ) (T.bwd h)
  let dSv := Vector.ofFn (fun h => O.norm (T.sing h) (lA h :: lB h :: singSink S h.val))
  let dS' : Fin T.len → L.Mor := fun h => dSv[h]
  let fwv := Vector.ofFn (fun h => O.fac (dS' h) (lA h))
  let bwv := Vector.ofFn (fun h => O.fac (dS' h) (lB h))
  O.assemble T S dR' dS' (fun h => fwv[h]) (fun h => bwv[h])

theorem normZM_eq : O.normZM T S = O.normZ T S := by
  rw [normZ_eq_assemble]
  simp only [normZM, Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta]
  rfl

/-- The memoised lift to `L.zz`. -/
def zzM : NormOps L.zz where
  isUnit := O.isUnitZ
  inv := O.invZ
  norm := O.normZM
  fac := O.facZ
  Deg := NormOps.DegZ O.Deg

theorem zzM_eq : O.zzM = O.zz := by
  unfold zzM NormOps.zz
  congr 1
  funext T S
  exact O.normZM_eq T S

/-- Memoised operations in every dimension. -/
def iterM : (n : ℕ) → NormOps (L.iter n)
  | 0 => O
  | n + 1 => (iterM n).zzM

theorem iterM_eq : ∀ n, O.iterM n = O.iter n
  | 0 => rfl
  | n + 1 => by
    rw [iterM, iter, zzM_eq, iterM_eq n]

/-! ## Memoisation through lists (kernel-friendly) -/

/-- Tabulate a function on `Fin n` through the list of its values, in index order.  In the
kernel, every index (whatever its proof term) reaches the same stored value. -/
def tab {α : Type} (n : ℕ) (f : Fin n → α) : Fin n → α :=
  let l := List.ofFn f
  fun i => l.get (Fin.cast List.length_ofFn.symm i)

theorem tab_eq {α : Type} (n : ℕ) (f : Fin n → α) : tab n f = f := by
  funext i
  simp [tab]

/-- The memoised construction, through lists. -/
def normZL : ZMap L :=
  let dR' := tab (T.len + 1) (O.dR T S)
  let lA : Fin T.len → L.Mor := fun h => L.comp (dR' h.castSucc) (T.fwd h)
  let lB : Fin T.len → L.Mor := fun h => L.comp (dR' h.succ) (T.bwd h)
  let dS' := tab T.len fun h => O.norm (T.sing h) (lA h :: lB h :: singSink S h.val)
  O.assemble T S dR' dS' (tab T.len fun h => O.fac (dS' h) (lA h))
    (tab T.len fun h => O.fac (dS' h) (lB h))

theorem normZL_eq : O.normZL T S = O.normZ T S := by
  rw [normZ_eq_assemble]
  simp only [normZL, tab_eq]
  rfl

/-- The list-memoised lift to `L.zz`. -/
def zzL : NormOps L.zz where
  isUnit := O.isUnitZ
  inv := O.invZ
  norm := O.normZL
  fac := O.facZ
  Deg := NormOps.DegZ O.Deg

theorem zzL_eq : O.zzL = O.zz := by
  unfold zzL NormOps.zz
  congr 1
  funext T S
  exact O.normZL_eq T S

/-- List-memoised operations in every dimension. -/
def iterL : (n : ℕ) → NormOps (L.iter n)
  | 0 => O
  | n + 1 => (iterL n).zzL

theorem iterL_eq : ∀ n, O.iterL n = O.iter n
  | 0 => rfl
  | n + 1 => by
    rw [iterL, iter, zzL_eq, iterL_eq n]

end NormOps

/-- Fast relative normalisation (memoised). -/
def relNormFast (P : Type) [PartialOrder P] [DecidableEq P] (n : ℕ)
    (T : NDiagram (Level.ofPreorder P) n) (S : List ((Level.ofPreorder P).iter n).Mor) :
    ((Level.ofPreorder P).iter n).Mor :=
  ((thinOps P).iterM n).norm T S

theorem relNormFast_eq (P : Type) [PartialOrder P] [DecidableEq P] (n : ℕ) :
    relNormFast P n = relNorm P n := by
  funext T S
  unfold relNormFast relNorm
  rw [NormOps.iterM_eq]

end Diagram.Theory.Normalize.Relative
