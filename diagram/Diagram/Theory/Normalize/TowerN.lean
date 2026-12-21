module

public import Diagram.Theory.Normalize.Total
public import Diagram.Theory.Reflection

/-!
# Diagram.Theory.Normalize.TowerN — towers of any height, the recursion, and its condition

Per-position encoding of cross labels; superseded for lawful labels by the dense encoding
of `Diagram.Theory.Normalize.ZTower` (`TC.isTop_N`), where terminality holds unconditionally.

Brief N-towerN, steps 1d–1e: strict normalisation of towers of height `n + 1`, by
the recursion "normalise the top bundle over its fixed base, reclassify it as labels
on the lower tower, recurse there" (Transfer Construction 2.48), proved terminal
through `Diagram.Theory.Reflection` one level at a time.

* **Shapes** (`TShape n`): the unlabelled chain of bundles below the top.
  - `TShape 0` is the point.
  - A `TShape (n+1)` is a `TShape n`, a bundle `E` over its graph, and targets `φ` for
    the cross incidences of `E`.  Its graph is the total poset `E.total φ`.
* **Towers** (`Tower n L`): a shape of height `n`, a top bundle over its graph, and
  fibre and cross labels in `L`.
  - `Tower.lower T c` is the height-`n` tower below `T`, labelled in `BX L` by the
    reclassification of a coarsening `c` of the top bundle.
* **Tower coarsenings** (`TowerNC n T`): a coarsening of the top bundle with cross
  labels, followed by a tower coarsening of the lower tower reclassified by it.
  - `R ≤ R'` iff `R'` retains less at every level (`Fam.le`).  This is a partial
    order: tower coarsenings are determined by their retained families
    (`TowerNC.eq_of_fam`).
* **The normaliser** `normalizeN`: `normalizeLB` on the top bundle, then recurse on
  the lower tower labelled by the normal form's classifier.
* **The compatibility condition** (`Compat`, Lemma 2.42 at every level): every lower
  coarsening admissible for the classifier of some top coarsening is admissible, with
  the same retained families, for the classifier of the fixed-base normal form.
* **Results.**
  - `towerGIN`: given compatibility at the top level, the Galois insertion of
    Transfer Prop. 2.44 between `TowerNC (n+1) T` and the lower coarsenings.
  - `towerCN_isTop_iff`: Thm. 2.45 at each level.
  - `exists_isTop_succ_iff`: a terminal coarsening exists iff one exists below.
  - **`normalizeN_isTop`**: under `Compat`, `normalizeN` is terminal among all tower
    coarsenings.  The proof is induction on `n` with `Reflection.isTop_u_iff`.
  - `TowerNCompat` proves `Compat` at height 2 when every
    pin is nontrivially labelled.  `Tests.Normalize.TowerN` shows that compatibility,
    and terminality itself, fail in the law-free model in general.
-/

@[expose] public section

namespace Diagram.Theory.Normalize

open Diagram.Theory.Shape LInt

/-! ## Shapes and towers -/

/-- Shapes of height `n` together with their graphs. -/
def TShapeG : ℕ → Σ T : Type, T → Graph
  | 0 => ⟨Unit, fun _ => Graph.point⟩
  | n + 1 => ⟨Σ S : (TShapeG n).1, Σ E : GBundle ((TShapeG n).2 S), E.CrossTgt,
      fun d => d.2.1.total d.2.2⟩

/-- **Shapes of height `n`**: the chain of bundles below the top of a tower. -/
abbrev TShape (n : ℕ) : Type := (TShapeG n).1

/-- The graph of a shape: the point, or the total poset of its top bundle. -/
abbrev TShape.graph {n : ℕ} (S : TShape n) : Graph := (TShapeG n).2 S

/-- The shape below. -/
abbrev TShape.lower {n : ℕ} (S : TShape (n + 1)) : TShape n := S.1

/-- The top bundle of a shape. -/
abbrev TShape.bundle {n : ℕ} (S : TShape (n + 1)) : GBundle S.lower.graph := S.2.1

/-- The cross targets of the top bundle of a shape. -/
abbrev TShape.tgts {n : ℕ} (S : TShape (n + 1)) : S.bundle.CrossTgt := S.2.2

theorem TShape.graph_succ {n : ℕ} (S : TShape (n + 1)) : S.graph = S.bundle.total S.tgts := rfl

/-- **A tower of height `n + 1`** labelled in `L`: a shape of height `n`, a top bundle
over its graph, and fibre and cross labels on the top bundle. -/
structure Tower (n : ℕ) (L : Level) where
  S : TShape n
  E : GBundle S.graph
  X : E.toO.Labels L
  cr : E.toO.Cross L

variable {L : Level}

/-- **The lower tower**: the shape below, labelled in `BX L` by the reclassification of a
coarsening of the top bundle. -/
def Tower.lower {n : ℕ} (T : Tower (n + 1) L) (c : LBCoarsening T.E.toO T.X T.cr) :
    Tower n (BX L) :=
  ⟨T.S.lower, T.S.bundle, reclassX (φ := T.S.tgts) (Y := T.E) c, reclassCr (φ := T.S.tgts) c⟩

/-- Stage 1: the fixed-base normal form of the top bundle. -/
def Tower.stage1 [DecidableEq L.Obj] [DecidableEq L.Mor] {n : ℕ} (T : Tower n L) :
    LBCoarsening T.E.toO T.X T.cr :=
  normalizeLB T.E.toO T.X T.cr

/-! ## Tower coarsenings -/

/-- **Tower coarsenings**: a coarsening of the top bundle with cross labels, then a tower
coarsening of the lower tower reclassified by it. -/
def TowerNC : (n : ℕ) → {L : Level} → [DecidableEq L.Obj] → [DecidableEq L.Mor] →
    Tower n L → Type
  | 0, _, _, _, T => LBCoarsening T.E.toO T.X T.cr
  | n + 1, _, _, _, T => Σ c : LBCoarsening T.E.toO T.X T.cr, TowerNC n (T.lower c)

/-- Retained families at every level of a shape with a top bundle. -/
def Fam : (n : ℕ) → (S : TShape n) → GBundle S.graph → Type
  | 0, _, E => ∀ b, Fin (E.len b) → Bool
  | n + 1, S, E => (∀ b, Fin (E.len b) → Bool) × Fam n S.lower S.bundle

/-- `F ≤ F'` iff `F'` retains less at every level. -/
def Fam.le : (n : ℕ) → {S : TShape n} → {E : GBundle S.graph} → Fam n S E → Fam n S E → Prop
  | 0, _, _, F, F' => ∀ b j, F' b j = true → F b j = true
  | n + 1, _, _, F, F' => (∀ b j, F'.1 b j = true → F.1 b j = true) ∧ Fam.le n F.2 F'.2

theorem Fam.le_refl : ∀ (n : ℕ) {S : TShape n} {E : GBundle S.graph} (F : Fam n S E), Fam.le n F F
  | 0, _, _, _ => fun _ _ h => h
  | n + 1, _, _, F => ⟨fun _ _ h => h, Fam.le_refl n F.2⟩

theorem Fam.le_trans : ∀ (n : ℕ) {S : TShape n} {E : GBundle S.graph} (F F' F'' : Fam n S E),
    Fam.le n F F' → Fam.le n F' F'' → Fam.le n F F''
  | 0, _, _, _, _, _, h, h' => fun b j x => h b j (h' b j x)
  | n + 1, _, _, _, _, _, h, h' =>
    ⟨fun b j x => h.1 b j (h'.1 b j x), Fam.le_trans n _ _ _ h.2 h'.2⟩

theorem Fam.le_antisymm : ∀ (n : ℕ) {S : TShape n} {E : GBundle S.graph} (F F' : Fam n S E),
    Fam.le n F F' → Fam.le n F' F → F = F'
  | 0, _, _, _, _, h, h' => funext fun b => funext fun j => Bool.eq_iff_iff.mpr ⟨h' b j, h b j⟩
  | n + 1, _, _, F, F', h, h' => by
    obtain ⟨F1, F2⟩ := F
    obtain ⟨F1', F2'⟩ := F'
    have e1 : F1 = F1' := funext fun b => funext fun j => Bool.eq_iff_iff.mpr ⟨h'.1 b j, h.1 b j⟩
    rw [e1, Fam.le_antisymm n F2 F2' h.2 h'.2]

section
variable [DecidableEq L.Obj] [DecidableEq L.Mor]

/-- The retained families of a tower coarsening. -/
def TowerNC.fam : (n : ℕ) → {L : Level} → [DecidableEq L.Obj] → [DecidableEq L.Mor] →
    {T : Tower n L} → TowerNC n T → Fam n T.S T.E
  | 0, _, _, _, _, c => BCoarsening.ret c
  | n + 1, _, _, _, _, R => (BCoarsening.ret R.1, TowerNC.fam n R.2)

/-- **Tower coarsenings are determined by their retained families.** -/
theorem TowerNC.eq_of_fam : ∀ (n : ℕ) {L : Level} [DecidableEq L.Obj] [DecidableEq L.Mor]
    {T : Tower n L} (R R' : TowerNC n T), TowerNC.fam n R = TowerNC.fam n R' → R = R'
  | 0, _, _, _, _, R, R', h => LBCoarsening.eq_of_ret R R' h
  | n + 1, _, _, _, T, R, R', h => by
    obtain ⟨c, Q⟩ := R
    obtain ⟨c', Q'⟩ := R'
    have e1 : c = c' := LBCoarsening.eq_of_ret c c' (congrArg Prod.fst h)
    subst e1
    have e2 := TowerNC.eq_of_fam n Q Q' (congrArg Prod.snd h)
    rw [e2]

instance (n : ℕ) (T : Tower n L) : PartialOrder (TowerNC n T) where
  le R R' := Fam.le n (TowerNC.fam n R) (TowerNC.fam n R')
  le_refl R := Fam.le_refl n _
  le_trans _ _ _ h h' := Fam.le_trans n _ _ _ h h'
  le_antisymm R R' h h' := TowerNC.eq_of_fam n R R' (Fam.le_antisymm n _ _ h h')

theorem TowerNC.le_iff {n : ℕ} {T : Tower n L} (R R' : TowerNC n T) :
    R ≤ R' ↔ Fam.le n (TowerNC.fam n R) (TowerNC.fam n R') := Iff.rfl

theorem TowerNC.le_succ_iff {n : ℕ} {T : Tower (n + 1) L} (R R' : TowerNC (n + 1) T) :
    R ≤ R' ↔ (∀ b j, R'.1.ret b j = true → R.1.ret b j = true) ∧
      Fam.le n (TowerNC.fam n R.2) (TowerNC.fam (T := T.lower R'.1) n R'.2) := Iff.rfl

/-! ## The normaliser -/

/-- **The normaliser of towers of height `n + 1`**: stage 1 on the top bundle, then
recursion on the lower tower reclassified by it. -/
def normalizeN : (n : ℕ) → {L : Level} → [DecidableEq L.Obj] → [DecidableEq L.Mor] →
    (T : Tower n L) → TowerNC n T
  | 0, _, _, _, T => T.stage1
  | n + 1, _, _, _, T => ⟨T.stage1, normalizeN n (T.lower T.stage1)⟩

/-- Every coarsening of the top bundle retains the fixed-base normal form's family. -/
theorem Tower.stage1_le {n : ℕ} (T : Tower n L) (c : LBCoarsening T.E.toO T.X T.cr)
    (b : Fin T.S.graph.n) (j : Fin (T.E.len b)) (h : T.stage1.ret b j = true) :
    c.ret b j = true := by
  have h' := (congrFun (congrFun (ret_normalizeLB T.E.toO T.X T.cr) b) j).symm.trans h
  obtain ⟨hc, hs⟩ := retFamily_feasibleLB c
  exact closureFam_aug_least c.ret hc hs b j h'

/-- **The compatibility condition** (Lemma 2.42 at every level): every tower coarsening
of a lower tower reclassified by a top coarsening has the retained families of a tower
coarsening of the lower tower reclassified by the normal form. -/
def Compat : (n : ℕ) → {L : Level} → [DecidableEq L.Obj] → [DecidableEq L.Mor] →
    Tower n L → Prop
  | 0, _, _, _, _ => True
  | n + 1, _, _, _, T =>
    (∀ R : TowerNC (n + 1) T,
        ∃ J : TowerNC n (T.lower T.stage1), TowerNC.fam n J = TowerNC.fam n R.2) ∧
      Compat n (T.lower T.stage1)

/-! ## The Galois insertion at one level (Prop. 2.44) -/

section Step
variable {n : ℕ} {T : Tower (n + 1) L}
  (hc : ∀ R : TowerNC (n + 1) T,
    ∃ J : TowerNC n (T.lower T.stage1), TowerNC.fam n J = TowerNC.fam n R.2)

/-- `Φ`: the lower part, transported to the normal form's classifier. -/
noncomputable def towerPhiN (R : TowerNC (n + 1) T) : TowerNC n (T.lower T.stage1) :=
  Classical.choose (hc R)

theorem fam_towerPhiN (R : TowerNC (n + 1) T) :
    TowerNC.fam n (towerPhiN hc R) = TowerNC.fam n R.2 := Classical.choose_spec (hc R)

/-- `Λ`: the fixed-base normal form on top. -/
def towerLamN (J : TowerNC n (T.lower T.stage1)) : TowerNC (n + 1) T := ⟨T.stage1, J⟩

/-- **Prop. 2.44 at one level**: `Φ ⊣ Λ` with `Φ ∘ Λ = id`. -/
noncomputable def towerGIN : GaloisInsertion (towerPhiN hc) towerLamN :=
  GaloisConnection.toGaloisInsertion
    (fun R J => by
      show Fam.le n _ _ ↔ (∀ b j, _ → _) ∧ Fam.le n _ _
      rw [fam_towerPhiN hc R]
      exact ⟨fun h => ⟨fun b j x => T.stage1_le R.1 b j x, h⟩, fun h => h.2⟩)
    (fun J => by
      show Fam.le n _ _
      rw [fam_towerPhiN hc (towerLamN J)]
      exact Fam.le_refl n _)

/-- **Thm. 2.45 at one level**: a tower coarsening is terminal iff its lower part is
terminal and its top part is the fixed-base normal form. -/
theorem towerCN_isTop_iff (R : TowerNC (n + 1) T) :
    IsTop R ↔ IsTop (towerPhiN hc R) ∧ towerLamN (towerPhiN hc R) ≤ R :=
  Reflection.isTop_iff (towerGIN hc)

include hc in
/-- **Recursion step**: a terminal tower coarsening exists iff one exists below. -/
theorem exists_isTop_succ_iff :
    (∃ R : TowerNC (n + 1) T, IsTop R) ↔ ∃ J : TowerNC n (T.lower T.stage1), IsTop J :=
  Reflection.exists_isTop_iff (towerGIN hc)

end Step

/-- At height 1 the normal form is terminal (no condition). -/
theorem normalizeN_isTop_zero (T : Tower 0 L) : IsTop (normalizeN 0 T) :=
  fun R b j h => T.stage1_le R b j h

/-- **The normaliser of towers is terminal among all tower coarsenings**, given the
compatibility condition at every level. -/
theorem normalizeN_isTop : ∀ (n : ℕ) {L : Level} [DecidableEq L.Obj] [DecidableEq L.Mor]
    (T : Tower n L), Compat n T → IsTop (normalizeN n T)
  | 0, _, _, _, T, _ => normalizeN_isTop_zero T
  | n + 1, _, _, _, T, h =>
    (Reflection.isTop_u_iff (towerGIN h.1) (J := normalizeN n (T.lower T.stage1))).2
      (normalizeN_isTop n _ h.2)

/-- Terminal tower coarsenings have the normal form's top part. -/
theorem eq_stage1_of_isTopN {n : ℕ} {T : Tower (n + 1) L}
    {R : TowerNC (n + 1) T} (h : IsTop R) : R.1 = T.stage1 := by
  apply LBCoarsening.eq_of_ret
  funext b j
  apply Bool.eq_iff_iff.mpr
  exact ⟨(h (normalizeN (n + 1) T)).1 b j, T.stage1_le R.1 b j⟩

/-- Under compatibility, a tower coarsening is terminal iff it equals the normal form. -/
theorem isTop_iff_eq_normalizeN {n : ℕ} {T : Tower n L} (hc : Compat n T) (R : TowerNC n T) :
    IsTop R ↔ R = normalizeN n T := by
  constructor
  · intro h
    exact le_antisymm (normalizeN_isTop n T hc R) (h _)
  · rintro rfl; exact normalizeN_isTop n T hc

/-! ## Feasible families, and when compatibility holds at height 2 -/

/-- The coarsening of a bundle with a given forward-closed family containing the seed. -/
def BCoarsening.ofFamily (B : OBundle) (X : B.Labels L) (R : ∀ b, Fin (B.len b) → Bool)
    (hR : B.ForwardClosed R) (hs : ∀ b j, nonTriv (X b) j = true → R b j = true) :
    BCoarsening B X where
  fib b := LCoarsening.ofFamily (X b) (R b) (hs b)
  closed := by
    intro a j h
    simp only [LCoarsening.ofFamily, ret_ofBits] at h ⊢
    exact hR a j h

theorem BCoarsening.ret_ofFamily (B : OBundle) (X : B.Labels L) (R : ∀ b, Fin (B.len b) → Bool)
    (hR : B.ForwardClosed R) (hs : ∀ b j, nonTriv (X b) j = true → R b j = true) :
    (BCoarsening.ofFamily B X R hR hs).ret = R := by
  funext b j; simp [BCoarsening.ret, BCoarsening.ofFamily, LCoarsening.ofFamily, ret_ofBits]

/-- An exact-pin coarsening with a given retained family: a forward-closed family is the
family of a coarsening iff it contains every nontrivially labelled or pinned singular. -/
theorem exists_LBCoarsening_iff (B : OBundle) (X : B.Labels L) (cr : B.Cross L)
    (R : ∀ b, Fin (B.len b) → Bool) (hR : B.ForwardClosed R) :
    (∃ c : LBCoarsening B X cr, c.ret = R) ↔
      ∀ b j, (nonTriv (X b) j || B.pin cr b j) = true → R b j = true := by
  constructor
  · rintro ⟨c, rfl⟩
    exact (retFamily_feasibleLB c).2
  · intro hs
    exact ⟨BCoarsening.ofFamily B (B.aug X cr) R hR
      (fun b j h => hs b j (by rw [← OBundle.nonTriv_aug]; exact h)),
      BCoarsening.ret_ofFamily _ _ _ _ _⟩

/-- **Compatibility at height 2** is the seed condition of Lemma 2.42: every singular of
the lower bundle that is nontrivially labelled or pinned by the classifier of the normal
form is retained by every lower coarsening for the classifier of any top coarsening.  It
holds in particular when the normal form's seed is contained in every top coarsening's
seed (`compat_one_of_seed_le`). -/
theorem compat_one_iff (T : Tower 1 L) :
    Compat 1 T ↔ ∀ R : TowerNC 1 T, ∀ b j,
      (nonTriv ((T.lower T.stage1).X b) j || T.S.bundle.toO.pin (T.lower T.stage1).cr b j) =
        true → R.2.ret b j = true := by
  constructor
  · rintro ⟨h, -⟩ R b j hj
    obtain ⟨J, hJ⟩ := h R
    have := (retFamily_feasibleLB (B := T.S.bundle.toO) J).2 b j hj
    have e : J.ret b j = R.2.ret b j := congrFun (congrFun hJ b) j
    rw [← e]; exact this
  · intro h
    refine ⟨fun R => ?_, trivial⟩
    obtain ⟨J, hJ⟩ := (exists_LBCoarsening_iff T.S.bundle.toO (T.lower T.stage1).X
      (T.lower T.stage1).cr R.2.ret (retFamily_feasibleLB (B := T.S.bundle.toO) R.2).1).2 (h R)
    exact ⟨J, hJ⟩

/-- **Lemma 2.42 at height 2, seed form**: if the classifier of the fixed-base normal form
pins or nontrivially labels no more lower singulars than that of any top coarsening, the
two-stage normaliser is terminal. -/
theorem compat_one_of_seed_le (T : Tower 1 L)
    (h : ∀ (c : LBCoarsening T.E.toO T.X T.cr) b j,
      (nonTriv ((T.lower T.stage1).X b) j || T.S.bundle.toO.pin (T.lower T.stage1).cr b j) =
        true →
      (nonTriv ((T.lower c).X b) j || T.S.bundle.toO.pin (T.lower c).cr b j) = true) :
    Compat 1 T :=
  (compat_one_iff T).2 fun R b j hj =>
    (retFamily_feasibleLB (B := T.S.bundle.toO) R.2).2 b j (h R.1 b j hj)

/-! ## Failure of terminality -/

/-- **No terminal coarsening at height 2** when some top coarsening admits a lower
coarsening deleting a singular that the normal form retains. -/
theorem not_exists_isTop_one {T : Tower 1 L} (R0 : TowerNC 1 T) (b : Fin T.S.lower.graph.n)
    (j : Fin (T.S.bundle.len b)) (h1 : (normalizeN 1 T).2.ret b j = true)
    (h0 : R0.2.ret b j = false) : ¬ ∃ R : TowerNC 1 T, IsTop R := by
  rintro ⟨⟨c, Q⟩, hR⟩
  have e : c = T.stage1 := eq_stage1_of_isTopN (R := ⟨c, Q⟩) hR
  subst e
  have hQ : Q.ret b j = true := (T.lower T.stage1).stage1_le Q b j h1
  have : R0.2.ret b j = true := (hR R0).2 b j hQ
  rw [h0] at this
  exact Bool.false_ne_true this

/-- **No terminal coarsening at height 3** when some tower coarsening deletes a bottom
singular that the normal form retains. -/
theorem not_exists_isTop_two {T : Tower 2 L} (R0 : TowerNC 2 T)
    (b : Fin T.S.lower.lower.graph.n) (j : Fin (T.S.lower.bundle.len b))
    (h1 : (normalizeN 2 T).2.2.ret b j = true) (h0 : R0.2.2.ret b j = false) :
    ¬ ∃ R : TowerNC 2 T, IsTop R := by
  rintro ⟨⟨c, q, Q⟩, hR⟩
  have e : c = T.stage1 := eq_stage1_of_isTopN (R := ⟨c, q, Q⟩) hR
  subst e
  have e2 : q = (T.lower T.stage1).stage1 := by
    apply LBCoarsening.eq_of_ret
    funext b' j'
    apply Bool.eq_iff_iff.mpr
    exact ⟨(hR (normalizeN 2 T)).2.1 b' j', (T.lower T.stage1).stage1_le q b' j'⟩
  subst e2
  have hQ : Q.ret b j = true :=
    ((T.lower T.stage1).lower (T.lower T.stage1).stage1).stage1_le Q b j h1
  have : R0.2.2.ret b j = true := (hR R0).2.2 b j hQ
  rw [h0] at this
  exact Bool.false_ne_true this

end

end Diagram.Theory.Normalize
