module

public import Diagram.Theory.Normalize.ZPullNF
public import Diagram.Theory.Normalize.ZComp
public import Diagram.Theory.Normalize.ZCoarsePull
public import Diagram.Theory.Normalize.ZFoldResp

/-!
# Diagram.Theory.Normalize.ZTower — top-first normalisation of dense towers

A **dense tower of height `n + 1`** over a base `T` is a valid dense bundle
`E : ZBundle T (L.iter n)`.  Unfolding peels off the bottom level: `E.unfold` is a dense
tower of height `n` over the total poset of `E`, labelled in `L.iter (n - 1)`.

* **Tower coarsenings** (`TC n E`): at height 1, a coarsening of the bundle over its fixed
  base; at height `n + 2`, a tower coarsening `R'` of the unfolding, followed by a
  coarsening of the bottom bundle reclassified by it, `fold B (target R')`.  The
  **target** of a tower coarsening is the coarsened tower, again over `T`.
* Tower coarsenings are ordered by retained families at every level (`R ≤ R'` iff `R'`
  retains less); they are determined by their retained families (`TC.eq_of_fam`), so this
  is a partial order.
* **The normaliser** `N n E` (Construction 2.48): normalise the top levels first
  (`N n (unfold E)`), reclassify, and normalise the bottom bundle over its fixed base.
  `NF n E` is its target, the strict normal form.
-/

@[expose] public section

namespace Diagram.Theory.Normalize

open Diagram.Theory.Shape LInt Relative ZBundle

variable {L : Level}

/-! ## Decidability at every iterate -/

/-- Decidable equality of objects and morphisms at every iterate. -/
def iterDec (L : Level) [DecidableEq L.Obj] [DecidableEq L.Mor] :
    ∀ n, DecidableEq (L.iter n).Obj × DecidableEq (L.iter n).Mor
  | 0 => (inferInstanceAs (DecidableEq L.Obj), inferInstanceAs (DecidableEq L.Mor))
  | n + 1 =>
    letI := (iterDec L n).1
    letI := (iterDec L n).2
    (inferInstanceAs (DecidableEq (Level.zz (L.iter n)).Obj),
      inferInstanceAs (DecidableEq (Level.zz (L.iter n)).Mor))

-- scoped, so that files reasoning classically about iterates are unaffected
namespace IterDec

scoped instance instDecEqIterObj [DecidableEq L.Obj] [DecidableEq L.Mor] (n : ℕ) :
    DecidableEq (L.iter n).Obj := (iterDec L n).1

scoped instance instDecEqIterMor [DecidableEq L.Obj] [DecidableEq L.Mor] (n : ℕ) :
    DecidableEq (L.iter n).Mor := (iterDec L n).2

end IterDec

open scoped IterDec

/-! ## Tower coarsenings -/

/-- Tower coarsenings of height `n + 1`, with their targets. -/
def TCG : (n : ℕ) → {T : Graph} → (E : ZBundle T (L.iter n)) → E.OK →
    Σ C : Type, (C → ZBundle T (L.iter n))
  | 0, _, E, hE => ⟨E.Coarsening hE.typed, fun c => nfOf c⟩
  | n + 1, _, E, hE =>
    ⟨Σ R' : (TCG n (E.unfold hE.typed) (unfold_ok hE)).1,
        (fold (E.toO hE.typed) ((TCG n (E.unfold hE.typed) (unfold_ok hE)).2 R')).Coarsening
          (fold_typed _ _),
      fun R => nfOf R.2⟩

/-- **Tower coarsenings** of a dense tower of height `n + 1`. -/
abbrev TC (n : ℕ) {T : Graph} (E : ZBundle T (L.iter n)) (hE : E.OK) : Type := (TCG n E hE).1

/-- The **target** of a tower coarsening: the coarsened tower. -/
abbrev TC.target {n : ℕ} {T : Graph} {E : ZBundle T (L.iter n)} {hE : E.OK} (R : TC n E hE) :
    ZBundle T (L.iter n) := (TCG n E hE).2 R

theorem TC.target_zero {T : Graph} {E : ZBundle T (L.iter 0)} {hE : E.OK} (c : TC 0 E hE) :
    TC.target c = nfOf c := rfl

theorem TC.target_succ {n : ℕ} {T : Graph} {E : ZBundle T (L.iter (n + 1))} {hE : E.OK}
    (R : TC (n + 1) E hE) : TC.target R = nfOf R.2 := rfl

/-- Retained families at every level of a tower. -/
def TFam : (n : ℕ) → {T : Graph} → (E : ZBundle T (L.iter n)) → E.OK → Type
  | 0, _, E, hE => ∀ b, Fin ((E.toO hE.typed).len b) → Bool
  | n + 1, _, E, hE => TFam n (E.unfold hE.typed) (unfold_ok hE) ×
      (∀ b, Fin ((E.toO hE.typed).len b) → Bool)

/-- `F ≤ F'` iff `F'` retains less at every level. -/
def TFam.le : (n : ℕ) → {T : Graph} → {E : ZBundle T (L.iter n)} → {hE : E.OK} →
    TFam n E hE → TFam n E hE → Prop
  | 0, _, _, _, F, F' => ∀ b j, F' b j = true → F b j = true
  | n + 1, _, _, _, F, F' => TFam.le n F.1 F'.1 ∧ ∀ b j, F'.2 b j = true → F.2 b j = true

theorem TFam.le_refl : ∀ (n : ℕ) {T : Graph} {E : ZBundle T (L.iter n)} {hE : E.OK}
    (F : TFam n E hE), TFam.le n F F
  | 0, _, _, _, _ => fun _ _ h => h
  | n + 1, _, _, _, F => ⟨TFam.le_refl n F.1, fun _ _ h => h⟩

theorem TFam.le_trans : ∀ (n : ℕ) {T : Graph} {E : ZBundle T (L.iter n)} {hE : E.OK}
    (F F' F'' : TFam n E hE), TFam.le n F F' → TFam.le n F' F'' → TFam.le n F F''
  | 0, _, _, _, _, _, _, h, h' => fun b j x => h b j (h' b j x)
  | n + 1, _, _, _, _, _, _, h, h' =>
    ⟨TFam.le_trans n _ _ _ h.1 h'.1, fun b j x => h.2 b j (h'.2 b j x)⟩

theorem TFam.le_antisymm : ∀ (n : ℕ) {T : Graph} {E : ZBundle T (L.iter n)} {hE : E.OK}
    (F F' : TFam n E hE), TFam.le n F F' → TFam.le n F' F → F = F'
  | 0, _, _, _, _, _, h, h' => funext fun b => funext fun j => Bool.eq_iff_iff.mpr ⟨h' b j, h b j⟩
  | n + 1, _, _, _, F, F', h, h' => by
    obtain ⟨F1, F2⟩ := F
    obtain ⟨F1', F2'⟩ := F'
    have e2 : F2 = F2' := funext fun b => funext fun j => Bool.eq_iff_iff.mpr ⟨h'.2 b j, h.2 b j⟩
    rw [e2, TFam.le_antisymm n F1 F1' h.1 h'.1]

/-- The retained families of a tower coarsening. -/
def TC.fam : (n : ℕ) → {T : Graph} → {E : ZBundle T (L.iter n)} → {hE : E.OK} →
    TC n E hE → TFam n E hE
  | 0, _, _, _, c => BCoarsening.ret c
  | n + 1, _, _, _, R => (TC.fam n R.1, BCoarsening.ret R.2)

/-- **Tower coarsenings are determined by their retained families.** -/
theorem TC.eq_of_fam : ∀ (n : ℕ) {T : Graph} {E : ZBundle T (L.iter n)} {hE : E.OK}
    (R R' : TC n E hE), TC.fam n R = TC.fam n R' → R = R'
  | 0, _, _, _, R, R', h => BCoarsening.eq_of_ret R R' h
  | n + 1, _, _, _, R, R', h => by
    obtain ⟨R1, c⟩ := R
    obtain ⟨R1', c'⟩ := R'
    have e1 : R1 = R1' := TC.eq_of_fam n R1 R1' (congrArg Prod.fst h)
    subst e1
    have e2 : c = c' := BCoarsening.eq_of_ret c c' (congrArg Prod.snd h)
    rw [e2]

instance (n : ℕ) {T : Graph} (E : ZBundle T (L.iter n)) (hE : E.OK) : PartialOrder (TC n E hE) where
  le R R' := TFam.le n (TC.fam n R) (TC.fam n R')
  le_refl R := TFam.le_refl n _
  le_trans _ _ _ h h' := TFam.le_trans n _ _ _ h h'
  le_antisymm R R' h h' := TC.eq_of_fam n R R' (TFam.le_antisymm n _ _ h h')

theorem TC.le_iff {n : ℕ} {T : Graph} {E : ZBundle T (L.iter n)} {hE : E.OK} (R R' : TC n E hE) :
    R ≤ R' ↔ TFam.le n (TC.fam n R) (TC.fam n R') := Iff.rfl

theorem TC.le_succ_iff {n : ℕ} {T : Graph} {E : ZBundle T (L.iter (n + 1))} {hE : E.OK}
    (R R' : TC (n + 1) E hE) :
    R ≤ R' ↔ R.1 ≤ R'.1 ∧ ∀ b j, R'.2.ret b j = true → R.2.ret b j = true := Iff.rfl

/-! ## The normaliser -/

section
variable [DecidableEq L.Obj] [DecidableEq L.Mor]

/-- **The top-first normaliser** (Construction 2.48): normalise the unfolding, reclassify,
and normalise the bottom bundle over its fixed base. -/
def TC.N : (n : ℕ) → {T : Graph} → (E : ZBundle T (L.iter n)) → (hE : E.OK) → TC n E hE
  | 0, _, E, hE => E.stage1 hE.typed
  | n + 1, _, E, hE =>
    ⟨TC.N n (E.unfold hE.typed) (unfold_ok hE),
      (fold (E.toO hE.typed) (TC.target (TC.N n (E.unfold hE.typed) (unfold_ok hE)))).stage1
        (fold_typed _ _)⟩

/-- **The strict normal form** of a dense tower: the target of the normaliser. -/
abbrev NF (n : ℕ) {T : Graph} (E : ZBundle T (L.iter n)) (hE : E.OK) : ZBundle T (L.iter n) :=
  TC.target (TC.N n E hE)

theorem NF_zero {T : Graph} (E : ZBundle T (L.iter 0)) (hE : E.OK) : NF 0 E hE = E.nf hE.typed :=
  rfl

theorem NF_succ (n : ℕ) {T : Graph} (E : ZBundle T (L.iter (n + 1))) (hE : E.OK) :
    NF (n + 1) E hE =
      (fold (E.toO hE.typed) (NF n (E.unfold hE.typed) (unfold_ok hE))).nf (fold_typed _ _) := rfl

theorem NF_congr (n : ℕ) {T : Graph} {E E' : ZBundle T (L.iter n)} (e : E = E') (hE : E.OK)
    (hE' : E'.OK) : NF n E hE = NF n E' hE' := by
  subst e; rfl

end

/-! ## Validity and functoriality of targets -/

/-- The empty relation. -/
def Rel.bot (T : Graph) : Rel T := fun _ _ _ => False

theorem Rel.parallel_bot (T : Graph) : (Rel.bot T).Parallel := fun _ _ _ h => h.elim

theorem ZBundle.resp_bot {T : Graph} {M : Level} (F : ZBundle T M) : F.Resp (Rel.bot T) :=
  fun _ _ _ h => h.elim

/-- **The target of every tower coarsening is valid**, and functorial over every relation the
tower respects. -/
theorem TC.target_ok (hL : Lawful L) : ∀ (n : ℕ) {T : Graph} (E : ZBundle T (L.iter n)) (hE : E.OK)
    (S : Rel T), S.Parallel → E.Resp S → ∀ R : TC n E hE, (TC.target R).OK ∧ (TC.target R).Resp S
  | 0, _, _, hE, _, hP, hS, c => ⟨nfOf_ok hL hE c, resp_nfOf hL hE c hP hS⟩
  | n + 1, _, E, hE, S, hP, hS, R => by
    have hL' := hL.iter n
    obtain ⟨hW, hWS⟩ := TC.target_ok hL n (E.unfold hE.typed) (unfold_ok hE) _
      (OBundle.parallel_relU _ S) (unfold_resp hL' hE hS) R.1
    obtain ⟨hF, hFS⟩ := fold_ok_resp hL' hE hS hP _ hW hWS
    exact ⟨nfOf_ok hL'.zz hF R.2, resp_nfOf hL'.zz hF R.2 hP hFS⟩

/-- The reclassified bottom bundle of every tower coarsening is valid. -/
theorem TC.fold_ok (hL : Lawful L) {n : ℕ} {T : Graph} {E : ZBundle T (L.iter (n + 1))} (hE : E.OK)
    (R : TC n (E.unfold hE.typed) (unfold_ok hE)) : (fold (E.toO hE.typed) (TC.target R)).OK := by
  have hL' := hL.iter n
  obtain ⟨hW, hWS⟩ := TC.target_ok hL n (E.unfold hE.typed) (unfold_ok hE) _
    (OBundle.parallel_relU _ (Rel.bot T)) (unfold_resp hL' hE E.resp_bot) R
  exact (fold_ok_resp hL' hE E.resp_bot (Rel.parallel_bot T) _ hW hWS).1

theorem TC.target_ok' (hL : Lawful L) {n : ℕ} {T : Graph} {E : ZBundle T (L.iter n)} (hE : E.OK)
    (R : TC n E hE) : (TC.target R).OK :=
  (TC.target_ok hL n E hE _ (Rel.parallel_bot T) E.resp_bot R).1

section
variable [DecidableEq L.Obj] [DecidableEq L.Mor]

theorem ZBundle.nf_congr {G : Graph} {M : Level} [DecidableEq M.Obj] [DecidableEq M.Mor]
    {E E' : ZBundle G M} (e : E = E') (h : E.Typed) (h' : E'.Typed) : E.nf h = E'.nf h' := by
  subst e; rfl

/-- **The normal form is valid.** -/
theorem NF_ok (hL : Lawful L) (n : ℕ) {T : Graph} (E : ZBundle T (L.iter n)) (hE : E.OK) :
    (NF n E hE).OK := TC.target_ok' hL hE _

/-- **(B) The normal form commutes with pullback along open maps.** -/
theorem NF_pull (hL : Lawful L) : ∀ (n : ℕ) {T T' : Graph} (q : GMap T' T), q.Open →
    ∀ (E : ZBundle T (L.iter n)) (hE : E.OK),
      NF n (pull q E) (pull_ok (hL.iter n) q hE) = pull q (NF n E hE)
  | 0, _, _, q, hq, _, hE => nf_pull hL q hE hq
  | n + 1, _, _, q, hq, E, hE => by
    have hL' := hL.iter n
    have hW : (NF n (E.unfold hE.typed) (unfold_ok hE)).OK := NF_ok hL n _ _
    have e1 : NF n ((pull q E).unfold (pull_typed q hE.typed)) (unfold_ok (pull_ok hL'.zz q hE)) =
        pull (q.lift E hE) (NF n (E.unfold hE.typed) (unfold_ok hE)) :=
      (NF_congr n (unfold_pull q E hE hL') _ (pull_ok hL' _ (unfold_ok hE))).trans
        (NF_pull hL n _ (lift_open q E hE hq) _ _)
    have hF : (fold (E.toO hE.typed) (NF n (E.unfold hE.typed) (unfold_ok hE))).OK :=
      TC.fold_ok hL hE _
    have step : ∀ (X : ZBundle (pullO q E hE).total (L.iter n))
        (_ : X = pull (q.lift E hE) (NF n (E.unfold hE.typed) (unfold_ok hE)))
        (h1 : (fold (pullO q E hE) X).Typed),
        (fold (pullO q E hE) X).nf h1 = pull q ((fold (E.toO hE.typed)
          (NF n (E.unfold hE.typed) (unfold_ok hE))).nf (fold_typed _ _)) := by
      intro X hX h1
      subst hX
      exact (ZBundle.nf_congr (fold_pull q E hE hL' _ hW) h1 (pull_typed q hF.typed)).trans
        (nf_pull hL'.zz q hF hq)
    exact step _ e1 _

/-- The key chain: for a tower coarsening `⟨R', c⟩`, the normal form of the unfolding is the
pullback, along the open map of `c`, of the normal form of the coarse unfolding. -/
theorem NF_unfold_eq_pull (hL : Lawful L) {n : ℕ} {T : Graph} {E : ZBundle T (L.iter (n + 1))}
    (hE : E.OK)
    (hC : ∀ R : TC n (E.unfold hE.typed) (unfold_ok hE),
      NF n (TC.target R) (TC.target_ok' hL _ R) = NF n (E.unfold hE.typed) (unfold_ok hE))
    (R : TC (n + 1) E hE) :
    NF n (E.unfold hE.typed) (unfold_ok hE) =
      pull (coarseQ R.2 (hL.iter n) (TC.fold_ok hL hE R.1))
        (NF n (coarseU R.2) (coarseU_ok R.2 (hL.iter n) (TC.fold_ok hL hE R.1))) :=
  (hC R.1).symm.trans ((NF_congr n (eq_pull_coarseQ R.2 (hL.iter n) (TC.fold_ok hL hE R.1))
    (TC.target_ok' hL _ R.1) (pull_ok (hL.iter n) _ (coarseU_ok R.2 (hL.iter n) (TC.fold_ok hL hE R.1)))).trans
    (NF_pull hL n _ (coarseQ_open R.2 (hL.iter n) (TC.fold_ok hL hE R.1)) _ _))

/-- **(C) Normalising the target of a tower coarsening gives the same normal form.** -/
theorem NF_target (hL : Lawful L) : ∀ (n : ℕ) {T : Graph} (E : ZBundle T (L.iter n)) (hE : E.OK)
    (R : TC n E hE), NF n (TC.target R) (TC.target_ok' hL hE R) = NF n E hE
  | 0, _, _, hE, c => nf_nfOf hL hE c
  | n + 1, _, E, hE, R => by
    have hL' := hL.iter n
    have hF := TC.fold_ok hL hE R.1
    set c := R.2
    have e := NF_unfold_eq_pull hL hE (NF_target hL n _ _) R
    set V := NF n (coarseU c) (coarseU_ok c hL' hF)
    have hV : V.OK := NF_ok hL n _ _
    show (fold (coarseO c) V).nf (fold_typed _ _) =
      (fold (E.toO hE.typed) (NF n (E.unfold hE.typed) (unfold_ok hE))).nf (fold_typed _ _)
    have step : ∀ (X : ZBundle (E.toO hE.typed).total (L.iter n)) (_ : X = pull (coarseQ c hL' hF) V)
        (hX : (fold (E.toO hE.typed) X).OK),
        (fold (coarseO c) V).nf (fold_typed _ _) = (fold (E.toO hE.typed) X).nf (fold_typed _ _) := by
      intro X hX hZ
      subst hX
      exact (ZBundle.nf_congr (nfOf_refoldC c hL' hF V hV).symm _ (typed_nfOf _)).trans
        (nf_nfOf hL'.zz hZ (refoldC c hL' hF V hV))
    exact step _ e (TC.fold_ok hL hE _)

/-- **(A) Terminality**: every tower coarsening is below the normaliser. -/
theorem TC.le_N (hL : Lawful L) : ∀ (n : ℕ) {T : Graph} (E : ZBundle T (L.iter n)) (hE : E.OK)
    (R : TC n E hE), R ≤ TC.N n E hE
  | 0, _, E, hE, c => fun b j h => E.stage1_le hE.typed c b j h
  | n + 1, _, E, hE, R => by
    have hL' := hL.iter n
    have hF := TC.fold_ok hL hE R.1
    refine ⟨TC.le_N hL n _ _ R.1, fun b j h => ?_⟩
    set c := R.2
    have e := NF_unfold_eq_pull hL hE (NF_target hL n _ _) R
    set V := NF n (coarseU c) (coarseU_ok c hL' hF)
    have hV : V.OK := NF_ok hL n _ _
    -- the stage-1 family is the closure; `c.ret` is feasible for it
    have h' := (congrFun (congrFun (ret_normalizeB _ _) b) j).symm.trans h
    refine OBundle.closureFam_least _ _ (fun b => ret (c.fib b).map) c.closed ?_ b j h'
    intro b j hj
    have hj' : nonTriv ((fold (E.toO hE.typed) (pull (coarseQ c hL' hF) V)).X (fold_typed _ _) b) j
        = true := by
      have step : ∀ (X : ZBundle (E.toO hE.typed).total (L.iter n)) (_ : X = pull (coarseQ c hL' hF) V),
          nonTriv ((fold (E.toO hE.typed) X).X (fold_typed _ _) b) j = true →
          nonTriv ((fold (E.toO hE.typed) (pull (coarseQ c hL' hF) V)).X (fold_typed _ _) b) j = true := by
        intro X hX h; subst hX; exact h
      exact step _ e hj
    exact (retFamily_feasible (refoldC c hL' hF V hV)).2 b j hj'

/-- **The normaliser is terminal among all tower coarsenings**, over a lawful level. -/
theorem TC.isTop_N (hL : Lawful L) (n : ℕ) {T : Graph} (E : ZBundle T (L.iter n)) (hE : E.OK) :
    IsTop (TC.N n E hE) := TC.le_N hL n E hE

/-- A tower coarsening is terminal iff it is the normaliser. -/
theorem TC.isTop_iff_eq_N (hL : Lawful L) {n : ℕ} {T : Graph} {E : ZBundle T (L.iter n)}
    {hE : E.OK} (R : TC n E hE) : IsTop R ↔ R = TC.N n E hE := by
  constructor
  · intro h; exact le_antisymm (TC.le_N hL n E hE R) (h _)
  · rintro rfl; exact TC.isTop_N hL n E hE

end

end Diagram.Theory.Normalize
