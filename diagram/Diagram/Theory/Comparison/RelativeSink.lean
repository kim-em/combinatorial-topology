module

public import Diagram.Theory.Comparison.IndexMaps
public import Mathlib.Data.Fintype.Card

/-!
# HRV relative (sink) normalisation and the essential identity (PLAN §7.2 N3)

HRV `2205.08952` §4 ("Essential identities", `arxiv.tex:1011–1035`, Fig `normalisation-sink`)
and Construction 13 (`arxiv.tex:1296–1351`), computed in the kernel on HRV's own label poset `ℕ`
(an `n`-diagram is an object of `Zⁿ(ℕ)`, `arxiv.tex:595`).

In a poset every isomorphism is an identity and every diagram commutes, so a one-level zigzag
is a pair of label sequences with `reg i ≤ sing i ≥ reg (i+1)` (`PZig`), a zigzag map is a
monotone singular map `fs` whose slices exist (`PHom.validB`: `X.reg (regDual fs i) ≤ Y.reg i`
and `X.sing j ≤ Y.sing (fs j)`), and the depth-0 normalisation of any sink is the identity.

* `relNorm1 Z S`: relative normalisation at depth 1. Step 4 of Construction 13 deletes a level
  iff both legs are isomorphisms (here: `reg i = sing i = reg (i+1)`) **and** no sink map hits
  it (`retainB`). `relNormDeg` is the degeneracy, `factor?` the factorisation of a sink map.
* `norm2`: Construction 13 at depth 2 for a one-cospan 2-zigzag `r0 -l→ s ←r- r1` with the
  empty sink. Stage 1 normalises the regular slices `r0`, `r1` absolutely; the sink at the
  singular slice `s` is `{d₀ ≫ l, d₁ ≫ r}` (`stage1Sink`); stage 2 normalises `s` relative to
  it; finally the outer cospan is deleted iff its new legs are isomorphisms.

**The N3 example** (`n3D`, labels `X = F = G = 1`, `Y = 0`; HRV draws it in a general `C`, and in
a poset the slices `F → X`, `G → X` force `F = G = X`):

```
T = r0 :  1 → 1 ← 0 → 1 ← 1      (normalised)
M = s  :  1 → 1 ← 1               (one identity cospan)
B = r1 :  1                        (length 0)
```

with `q : T → M` (`fs = [0, 0]`) and `p : B → M` (`fs = []`). Kernel-checked results:

* `n3_stage1`: the stage-1 sink at `M` is `{q, p}` (regular slices already normal);
* `n3_stage2`: relative to `{q, p}` the identity level of `M` is **retained** (it is in the
  image of `q`), so `relNorm1 M {q, p} = M`;
* `n3_norm2`: the 2-zigzag is already normal (`norm2 n3D = kept n3D`), as HRV states;
* `n3_naive`: normalising `M` alone (empty sink) gives the length-0 zigzag `1`, and there is no
  zigzag map `T → 1` (it would need `Fin 2 → Fin 0`);
* `n3_inner`: the inner negative test of PLAN N3: with sink `{id_M}` the level is retained;
  with the empty sink it disappears.
-/

@[expose] public section

namespace Diagram.Theory.Comparison

/-- The `t`-th index (from `0`) at which `p` holds. -/
def nthTrue : {n : ℕ} → (p : Fin n → Bool) → Fin (countFin p) → Fin n
  | 0, _, t => t.elim0
  | _ + 1, p, t =>
    if h : p 0 = true then
      if ht : t.val = 0 then 0
      else (nthTrue (fun i => p i.succ) ⟨t.val - 1, by
        have := t.isLt; simp only [countFin, h, ite_true] at this; omega⟩).succ
    else (nthTrue (fun i => p i.succ) ⟨t.val, by
        have := t.isLt; simp only [countFin, h] at this; simpa using this⟩).succ

/-- A one-level zigzag in the poset `ℕ`. -/
structure PZig where
  len : ℕ
  reg : Fin (len + 1) → ℕ
  sing : Fin len → ℕ

namespace PZig

/-- Legs exist: `reg i ≤ sing i ≥ reg (i+1)`. -/
def validB (Z : PZig) : Bool :=
  allFin fun i => decide (Z.reg i.castSucc ≤ Z.sing i) && decide (Z.reg i.succ ≤ Z.sing i)

/-- Level `i` has both legs isomorphisms (in a poset: identities). -/
def isoLevelB (Z : PZig) (i : Fin Z.len) : Bool :=
  Z.reg i.castSucc == Z.sing i && Z.reg i.succ == Z.sing i

/-- Label sequences `(regular, singular)`. -/
def toLists (Z : PZig) : List ℕ × List ℕ :=
  ((finList _).map Z.reg, (finList _).map Z.sing)

/-- Keep the levels where `keep` holds (all deleted levels must be identity levels). -/
def restrict (Z : PZig) (keep : Fin Z.len → Bool) : PZig where
  len := countFin keep
  reg := fun t => if h : t.val < countFin keep then Z.reg (nthTrue keep ⟨t.val, h⟩).castSucc
    else Z.reg (Fin.last _)
  sing := fun t => Z.sing (nthTrue keep t)

end PZig

/-- A zigzag map of `ℕ`-labelled zigzags, recorded by its singular map. -/
structure PHom (X Y : PZig) where
  fs : Fin X.len → Fin Y.len

namespace PHom

variable {X Y W : PZig}

/-- `fs` is monotone and every regular and singular slice exists. -/
def validB (f : PHom X Y) : Bool :=
  monoB f.fs && (allFin fun i => decide (X.reg (regDual f.fs i) ≤ Y.reg i)) &&
    allFin fun j => decide (X.sing j ≤ Y.sing (f.fs j))

def id (X : PZig) : PHom X X := ⟨fun j => j⟩

def comp (f : PHom X Y) (g : PHom Y W) : PHom X W := ⟨fun j => g.fs (f.fs j)⟩

/-- In `Z(ℕ)` an isomorphism is an identity: bijective `fs` and equal slices. -/
def isIsoB (f : PHom X Y) : Bool :=
  X.len == Y.len && (allFin fun j => (f.fs j).val == j.val) &&
    (allFin fun i => X.reg (regDual f.fs i) == Y.reg i) &&
    allFin fun j => X.sing j == Y.sing (f.fs j)

/-- The singular-map shadow of an isomorphism forces equal lengths (`π : Z(C) → Δ₊`). -/
theorem len_eq_of_inverse (f : PHom X Y) (g : PHom Y X) (h₁ : ∀ j, g.fs (f.fs j) = j)
    (h₂ : ∀ j, f.fs (g.fs j) = j) : X.len = Y.len := by
  exact Fin.equiv_iff_eq.1 ⟨⟨f.fs, g.fs, h₁, h₂⟩⟩

/-- Singular map as a list. -/
def fsList (f : PHom X Y) : List ℕ := (finList _).map fun j => (f.fs j).val

end PHom

/-- A sink map into `Z`. -/
structure SinkMap (Z : PZig) where
  src : PZig
  map : PHom src Z

/-- A sink `(Z, {fᵢ : Aᵢ → Z})`. -/
abbrev Sink (Z : PZig) := List (SinkMap Z)

/-- Retain level `i` unless it is an iso level outside the image of every sink map
(Construction 13 step 4). -/
def retainB (Z : PZig) (S : Sink Z) (i : Fin Z.len) : Bool :=
  !Z.isoLevelB i || S.any fun m => anyFin fun j => m.map.fs j == i

/-- Relative normalisation at depth 1. -/
def relNorm1 (Z : PZig) (S : Sink Z) : PZig := Z.restrict (retainB Z S)

/-- The normalising degeneracy `relNorm1 Z S → Z`. -/
def relNormDeg (Z : PZig) (S : Sink Z) : PHom (relNorm1 Z S) Z := ⟨nthTrue (retainB Z S)⟩

/-- Position of `i` among the kept levels. -/
def rankIn {n : ℕ} (keep : Fin n → Bool) (i : Fin n) : Option (Fin (countFin keep)) :=
  firstFin fun t => nthTrue keep t == i

/-- Factorisation of a map through the kept levels, if every image is kept. -/
def factorFs? {a n : ℕ} (keep : Fin n → Bool) (f : Fin a → Fin n) :
    Option (Fin a → Fin (countFin keep)) :=
  if h : allFin (fun j => (rankIn keep (f j)).isSome) = true then
    some fun j => (rankIn keep (f j)).get ((allFin_iff _).1 h j)
  else none

/-- The factorisation of a sink map through `relNorm1 Z S`. -/
def factor? {Z : PZig} (S : Sink Z) {A : PZig} (f : PHom A Z) : Option (PHom A (relNorm1 Z S)) :=
  (factorFs? (retainB Z S) f.fs).map fun g => ⟨g⟩

/-! ### Depth 2: one cospan of zigzags -/

/-- A length-1 zigzag in `Z(ℕ)`: `r0 -l→ s ←r- r1`. -/
structure Cospan2 where
  r0 : PZig
  s : PZig
  r1 : PZig
  l : PHom r0 s
  r : PHom r1 s

/-- All components exist. -/
def Cospan2.validB (D : Cospan2) : Bool :=
  D.r0.validB && D.s.validB && D.r1.validB && D.l.validB && D.r.validB

/-- Shape summary: label lists of `r0, s, r1` and the singular maps of the legs. -/
def Cospan2.summary (D : Cospan2) :
    (List ℕ × List ℕ) × (List ℕ × List ℕ) × (List ℕ × List ℕ) × List ℕ × List ℕ :=
  (D.r0.toLists, D.s.toLists, D.r1.toLists, D.l.fsList, D.r.fsList)

/-- Stage 1: the sink at the singular slice, `{d₀ ≫ l, d₁ ≫ r}`, with `dᵢ` the absolute
normalisations of the regular slices. -/
def stage1Sink (D : Cospan2) : Sink D.s :=
  [⟨relNorm1 D.r0 [], (relNormDeg D.r0 []).comp D.l⟩, ⟨relNorm1 D.r1 [], (relNormDeg D.r1 []).comp D.r⟩]

/-- Result of normalising a one-cospan 2-zigzag. -/
inductive Norm2 where
  /-- The cospan was deleted; the result is the length-0 2-zigzag on this zigzag. -/
  | deleted (Z : PZig)
  /-- The cospan was kept. -/
  | kept (D : Cospan2)
  /-- A sink map failed to factor (does not happen for valid input). -/
  | failed

/-- Construction 13 at depth 2, empty outer sink. -/
def norm2 (D : Cospan2) : Norm2 :=
  let S := stage1Sink D
  match factor? S ((relNormDeg D.r0 []).comp D.l), factor? S ((relNormDeg D.r1 []).comp D.r) with
  | some l', some r' =>
    if l'.isIsoB && r'.isIsoB then .deleted (relNorm1 D.r0 [])
    else .kept ⟨relNorm1 D.r0 [], relNorm1 D.s S, relNorm1 D.r1 [], l', r'⟩
  | _, _ => .failed

/-- The kept cospan, if any. -/
def Norm2.kept? : Norm2 → Option Cospan2
  | .kept D => some D
  | _ => none

/-! ### The N3 example -/

/-- A zigzag from label lists (junk `0` out of range). -/
def PZig.ofLists (len : ℕ) (reg sing : List ℕ) : PZig :=
  ⟨len, fun i => reg.getD i.val 0, fun j => sing.getD j.val 0⟩

/-- A zigzag map from a list of singular values (junk `0` out of range; only used with
in-range values, as `validB`/`fsList` confirm). -/
def PHom.ofList {X Y : PZig} (hY : 0 < Y.len ∨ X.len = 0) (fs : List ℕ) : PHom X Y :=
  ⟨fun j => ⟨fs.getD j.val 0 % Y.len, Nat.mod_lt _ (hY.resolve_right (by have := j.isLt; omega))⟩⟩

/-- `T : 1 → 1 ← 0 → 1 ← 1`. -/
def n3T : PZig := .ofLists 2 [1, 0, 1] [1, 1]
/-- `M : 1 → 1 ← 1`, an identity cospan. -/
def n3M : PZig := .ofLists 1 [1, 1] [1]
/-- `B : 1`, length 0. -/
def n3B : PZig := .ofLists 0 [1] []
/-- `q : T → M`, both singular heights to the one of `M`. -/
def n3q : PHom n3T n3M := .ofList (.inl Nat.one_pos) [0, 0]
/-- `p : B → M`, empty singular map. -/
def n3p : PHom n3B n3M := .ofList (.inr rfl) []
/-- The 2-zigzag `T -q→ M ←p- B` of HRV Fig `normalisation-sink`. -/
def n3D : Cospan2 := ⟨n3T, n3M, n3B, n3q, n3p⟩

theorem n3_valid : n3D.validB = true := by decide +kernel

/-- `T` and `B` are normal: absolute normalisation does nothing. -/
theorem n3_regular_normal :
    (relNorm1 n3T []).toLists = n3T.toLists ∧ (relNorm1 n3B []).toLists = n3B.toLists := by
  decide +kernel

/-- Stage 1: the sink at `M` is `{q, p}` (domains `T`, `B`; singular maps `[0,0]`, `[]`). -/
theorem n3_stage1 :
    (stage1Sink n3D).map (fun m => (m.src.toLists, m.map.fsList)) =
      [(n3T.toLists, [0, 0]), (n3B.toLists, [])] ∧
    (stage1Sink n3D).all (fun m => m.map.validB) = true := by
  decide +kernel

/-- Stage 2: relative to `{q, p}` the identity level of `M` is retained (it is hit by `q`). -/
theorem n3_stage2 :
    n3M.isoLevelB ⟨0, by decide⟩ = true ∧
    retainB n3M (stage1Sink n3D) ⟨0, by decide⟩ = true ∧
    (relNorm1 n3M (stage1Sink n3D)).toLists = n3M.toLists := by
  decide +kernel

/-- The normal form of the 2-zigzag is itself: HRV's "already normalised" structure. -/
theorem n3_norm2 : ((norm2 n3D).kept?.map Cospan2.summary) = some n3D.summary := by
  decide +kernel

/-- The factorisations and degeneracies produced are valid zigzag maps. -/
theorem n3_maps_valid :
    ((norm2 n3D).kept?.map Cospan2.validB) = some true ∧
    (relNormDeg n3M (stage1Sink n3D)).validB = true := by
  decide +kernel

/-- Naive levelwise normalisation of `M` deletes the essential identity ... -/
theorem n3_naive : (relNorm1 n3M []).toLists = ([1], []) ∧ (relNorm1 n3M []).len = 0 := by
  decide +kernel

/-- ... and then `q` has no replacement: there is no zigzag map `T → relNorm1 M []`. -/
theorem n3_naive_no_map (f : PHom n3T (relNorm1 n3M [])) : False := by
  have h : (relNorm1 n3M []).len = 0 := by decide +kernel
  exact (h ▸ f.fs ⟨0, by decide⟩ : Fin 0).elim0

/-- PLAN N3 inner negative test: the identity cospan supplied with its identity as incoming map
keeps its level; with the empty sink the level disappears. -/
theorem n3_inner :
    (relNorm1 n3M [⟨n3M, PHom.id n3M⟩]).toLists = n3M.toLists ∧
    (relNorm1 n3M []).len = 0 ∧
    (factor? [⟨n3M, PHom.id n3M⟩] (PHom.id n3M)).isSome = true ∧
    (factor? ([] : Sink n3M) (PHom.id n3M)).isSome = false := by
  decide +kernel

end Diagram.Theory.Comparison
