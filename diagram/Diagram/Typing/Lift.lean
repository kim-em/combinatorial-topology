module

public import Diagram.Typing.SubEmb

/-!
# Diagram.Typing.Lift — parts of a diagram, lifted through the levels

An operation `F` on one level (`LOp`: objects and maps) lifts to zigzags slice by slice
(`liftZ`, `liftZM`).  A *part* of `F` is an embedding `pe X` of `F X` with restriction `R X`,
stable under pullback along `F f` and with downward closed image (`PartOK`).  Parts lift
(`PartOK.zz`): the part of a lifted zigzag is the window of all its heights, with the part of
each slice.

This is how the pieces of a whiskered diagram are found at every depth: the factor and the
whiskering diagram are parts at the level where the whiskering happens, and every level above
it is a lift.
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Theory.Shape Diagram.Core Diagram.Theory.Normalize.Relative

variable {L : Level}

/-- An operation on the objects and maps of one level. -/
structure LOp (L : Level) where
  o : L.Obj → L.Obj
  m : L.Mor → L.Mor

/-- Apply an operation to every slice and leg. -/
def liftZ (F : LOp L) (X : Zigzag L) : Zigzag L where
  len := X.len
  reg i := F.o (X.reg i)
  sing j := F.o (X.sing j)
  fwd j := F.m (X.fwd j)
  bwd j := F.m (X.bwd j)

/-- Apply an operation to every component of a zigzag map. -/
def liftZM (F : LOp L) (f : ZMap L) : ZMap L where
  dom := liftZ F f.dom
  cod := liftZ F f.cod
  sing := f.sing
  reg := f.reg
  singC j := F.m (f.singC j)
  regC i := F.m (f.regC i)

/-- The operation one level up. -/
def LOp.zz (F : LOp L) : LOp L.zz := ⟨liftZ F, liftZM F⟩

/-- The part embeddings of all heights, interleaved. -/
def ilv (pe : L.Obj → Emb) (X : Zigzag L) : List Emb :=
  List.ofFn (n := 2 * X.len + 1) fun y =>
    if h : y.val % 2 = 0 then pe (X.reg ⟨y.val / 2, by omega⟩)
    else pe (X.sing ⟨y.val / 2, by omega⟩)

/-- The part of a lifted zigzag: all heights, with the part of each slice. -/
def peZ (pe : L.Obj → Emb) (X : Zigzag L) : Emb := .win 0 X.len (ilv pe X)

theorem ilv_length (pe : L.Obj → Emb) (X : Zigzag L) : (ilv pe X).length = 2 * X.len + 1 := by
  simp [ilv]

theorem ilv_reg (pe : L.Obj → Emb) (X : Zigzag L) (i : Nat) (h : i < X.len + 1) :
    (ilv pe X)[2 * i]? = some (pe (X.reg ⟨i, h⟩)) := by
  simp only [ilv, List.getElem?_ofFn]
  rw [dite_eq_left_of_eq_true (eq_true (by omega))]
  simp only [Option.some.injEq]
  rw [dite_eq_left_of_eq_true (eq_true (by omega))]
  congr 2; ext; simp

theorem ilv_sing (pe : L.Obj → Emb) (X : Zigzag L) (j : Nat) (h : j < X.len) :
    (ilv pe X)[2 * j + 1]? = some (pe (X.sing ⟨j, h⟩)) := by
  simp only [ilv, List.getElem?_ofFn]
  rw [dite_eq_left_of_eq_true (eq_true (by omega))]
  simp only [Option.some.injEq]
  rw [dite_eq_right_of_eq_false (eq_false (by omega))]
  congr 2; ext; simp; omega

theorem ilv_reg' (pe : L.Obj → Emb) (X : Zigzag L) (i : Nat) (h : i < X.len + 1) {e : Emb}
    (he : (ilv pe X)[2 * i]? = some e) : e = pe (X.reg ⟨i, h⟩) := by
  rw [ilv_reg pe X i h, Option.some.injEq] at he; exact he.symm

theorem ilv_sing' (pe : L.Obj → Emb) (X : Zigzag L) (j : Nat) (h : j < X.len) {e : Emb}
    (he : (ilv pe X)[2 * j + 1]? = some e) : e = pe (X.sing ⟨j, h⟩) := by
  rw [ilv_sing pe X j h, Option.some.injEq] at he; exact he.symm

theorem inImg_peZ_reg (pe : L.Obj → Emb) (X : Zigzag L) (i : Nat) (a : List Height) :
    inImg (.regular i :: a) (peZ pe X) ↔ ∃ h : i < X.len + 1, inImg a (pe (X.reg ⟨i, h⟩)) := by
  rw [peZ, inImg_win, fib_iff]
  simp only [Height.toNat, Nat.mul_zero, Nat.sub_zero, Nat.zero_le, true_and, ilv_length]
  constructor
  · rintro ⟨h, ha⟩
    have hi : i < X.len + 1 := by omega
    refine ⟨hi, ?_⟩
    have := ilv_reg pe X i hi
    rw [List.getElem?_eq_getElem (by rw [ilv_length]; exact h), Option.some.injEq] at this
    rwa [this] at ha
  · rintro ⟨hi, ha⟩
    have h : 2 * i < (ilv pe X).length := by rw [ilv_length]; omega
    refine ⟨by rw [ilv_length] at h; exact h, ?_⟩
    have := ilv_reg pe X i hi
    rw [List.getElem?_eq_getElem h, Option.some.injEq] at this
    rwa [this]

theorem inImg_peZ_sing (pe : L.Obj → Emb) (X : Zigzag L) (j : Nat) (a : List Height) :
    inImg (.singular j :: a) (peZ pe X) ↔ ∃ h : j < X.len, inImg a (pe (X.sing ⟨j, h⟩)) := by
  rw [peZ, inImg_win, fib_iff]
  simp only [Height.toNat, Nat.mul_zero, Nat.sub_zero, Nat.zero_le, true_and, ilv_length]
  constructor
  · rintro ⟨h, ha⟩
    have hj : j < X.len := by omega
    refine ⟨hj, ?_⟩
    have := ilv_sing pe X j hj
    rw [List.getElem?_eq_getElem (by rw [ilv_length]; exact h), Option.some.injEq] at this
    rwa [this] at ha
  · rintro ⟨hj, ha⟩
    have h : 2 * j + 1 < (ilv pe X).length := by rw [ilv_length]; omega
    refine ⟨by rw [ilv_length] at h; exact h, ?_⟩
    have := ilv_sing pe X j hj
    rw [List.getElem?_eq_getElem h, Option.some.injEq] at this
    rwa [this]

theorem inImg_peZ_nil (pe : L.Obj → Emb) (X : Zigzag L) : ¬ inImg [] (peZ pe X) := fun h => h

variable {O : NbOps L} {P : PtOps L}

/-- A part of an operation `F`, on the objects and maps satisfying `VO`, `VM`: the embedding
`pe X` of `F X` restricts to `R X`, pulls back along `F f` to the part of the source with
restricted map `R f`, and has downward closed image. -/
structure PartOK (O : NbOps L) (P : PtOps L) (F R : LOp L) (pe : L.Obj → Emb)
    (VO : L.Obj → Prop) (VM : L.Mor → Prop) : Prop where
  okO : ∀ X, VO X → L.ObjOK (F.o X)
  okM : ∀ f, VM f → L.MorOK (F.m f)
  vsrc : ∀ f, VM f → VO (L.src f)
  vtgt : ∀ f, VM f → VO (L.tgt f)
  src : ∀ f, VM f → L.src (F.m f) = F.o (L.src f)
  tgt : ∀ f, VM f → L.tgt (F.m f) = F.o (L.tgt f)
  good : ∀ X, VO X → P.good (F.o X) (pe X)
  res : ∀ X, VO X → O.restrict (F.o X) (pe X) = some (R.o X)
  pb : ∀ f, VM f → O.pullback (F.m f) (pe (L.tgt f)) = some (pe (L.src f), R.m f)
  down : ∀ X, VO X → ∀ c p, inImg p (pe X) → P.le (F.o X) c p → inImg c (pe X)

/-- The side conditions one level up, on zigzags. -/
def VOz (F : LOp L) (VO : L.Obj → Prop) (VM : L.Mor → Prop) (X : Zigzag L) : Prop :=
  X.OK ∧ (liftZ F X).OK ∧ (∀ i, VO (X.reg i)) ∧ (∀ j, VO (X.sing j)) ∧ (∀ j, VM (X.fwd j)) ∧
    (∀ j, VM (X.bwd j))

/-- The side conditions one level up, on zigzag maps. -/
def VMz (F : LOp L) (VO : L.Obj → Prop) (VM : L.Mor → Prop) (f : ZMap L) : Prop :=
  f.OK ∧ (liftZM F f).OK ∧ VOz F VO VM f.dom ∧ VOz F VO VM f.cod ∧ (∀ j, VM (f.singC j)) ∧
    (∀ i, VM (f.regC i))

/-- Parts covering every point at one level cover every point one level up. -/
theorem cover_zz {ι : Type} {F : LOp L} {pe : ι → L.Obj → Emb} {VO : L.Obj → Prop}
    {VM : L.Mor → Prop}
    (hc : ∀ X, VO X → ∀ p, P.le (F.o X) p p → ∃ k, inImg p (pe k X))
    {X : Zigzag L} (hX : VOz F VO VM X) (p : List Height) (hp : leZ P (liftZ F X) p p) :
    ∃ k, inImg p (peZ (pe k) X) := by
  obtain ⟨-, -, hR, hS, -, -⟩ := hX
  match p, hp with
  | .regular i :: q, hp =>
    obtain ⟨-, hi, hq⟩ := hp
    obtain ⟨k, hk⟩ := hc _ (hR _) q hq
    exact ⟨k, (inImg_peZ_reg _ X i q).2 ⟨hi, hk⟩⟩
  | .singular j :: q, hp =>
    obtain ⟨-, hj, hq⟩ := hp
    obtain ⟨k, hk⟩ := hc _ (hS _) q hq
    exact ⟨k, (inImg_peZ_sing _ X j q).2 ⟨hj, hk⟩⟩
  | [], hp => exact hp.elim

section Zz

variable {F R : LOp L} {pe : L.Obj → Emb} {VO : L.Obj → Prop} {VM : L.Mor → Prop}
  (hP : PtBnd P) (hN : NbBnd O P) (hB : PbBnd O P) (hp : PartOK O P F R pe VO VM)

include hN hp in
/-- The preimage of a part under `F f` is the part of the source. -/
theorem PartOK.pre {m : L.Mor} (hm : VM m) (a : List Height) :
    (∃ c, inImg c (pe (L.tgt m)) ∧ P.rel (F.m m) a c) ↔ inImg a (pe (L.src m)) := by
  obtain ⟨e', g', hpb, -, him⟩ := hN.PB (F.m m) (pe (L.tgt m)) (hp.okM m hm)
    (by rw [hp.tgt m hm]; exact hp.good _ (hp.vtgt m hm))
  rw [hp.pb m hm, Option.some.injEq, Prod.mk.injEq] at hpb
  obtain ⟨rfl, rfl⟩ := hpb
  exact (him a).symm

theorem fin_zero_add {n : Nat} (i : Nat) (h : 0 + i < n) : (⟨0 + i, h⟩ : Fin n) = ⟨i, by omega⟩ :=
  Fin.ext (Nat.zero_add i)

include hN hp in
theorem PartOK.good_zz {X : Zigzag L} (hX : VOz F VO VM X) : goodZ P (liftZ F X) (peZ pe X) := by
  obtain ⟨hXo, -, hR, hS, hF, hBw⟩ := hX
  refine ⟨Nat.zero_le _, le_refl _, by rw [ilv_length]; rfl, fun i e he h => ?_,
    fun j e he h => ?_⟩
  · simp only [liftZ] at h
    rw [ilv_reg' pe X i (by omega) he]
    show P.good (F.o (X.reg ⟨0 + i, h⟩)) _
    rw [fin_zero_add]; exact hp.good _ (hR _)
  · simp only [liftZ] at h
    rw [ilv_sing' pe X j (by omega) he]
    show P.good (F.o (X.sing ⟨0 + j, h⟩)) _ ∧
      (∀ e₀, _ → ∀ a, _ ↔ Pre (P.rel (F.m (X.fwd ⟨0 + j, h⟩))) _ a) ∧
      (∀ e₁, _ → ∀ a, _ ↔ Pre (P.rel (F.m (X.bwd ⟨0 + j, h⟩))) _ a)
    rw [fin_zero_add]
    refine ⟨hp.good _ (hS _), fun e₀ he₀ a => ?_, fun e₁ he₁ a => ?_⟩
    · rw [ilv_reg' pe X j (by omega) he₀]
      have := hp.pre hN (hF ⟨j, by omega⟩) a
      rw [hXo.fwd_src, hXo.fwd_tgt] at this
      exact this.symm
    · rw [show 2 * j + 2 = 2 * (j + 1) by omega] at he₁
      rw [ilv_reg' pe X (j + 1) (by omega) he₁]
      have := hp.pre hN (hBw ⟨j, by omega⟩) a
      rw [hXo.bwd_src, hXo.bwd_tgt] at this
      exact this.symm

include hN hB hp in
theorem PartOK.res_zz {X : Zigzag L} (hX : VOz F VO VM X) :
    restrictZ O (liftZ F X) (peZ pe X) = some (liftZ R X) := by
  have hg := hp.good_zz hN hX
  obtain ⟨hXo, hFo, hR, hS, hF, hBw⟩ := hX
  obtain ⟨N, hN', -⟩ := goodZ_restrict hN hFo hg
  show restrictZ O (liftZ F X) (.win 0 X.len (ilv pe X)) = _
  rw [hN']
  obtain ⟨hl, R1, S1⟩ := restrictZ_sem hN hB.uniq hFo hg hN'
  congr 1
  refine zigzag_ext (by rw [hl]; rfl) (fun ⟨i, hi⟩ => ?_) (fun ⟨j, hj⟩ => ?_) (fun ⟨j, hj⟩ => ?_)
    (fun ⟨j, hj⟩ => ?_)
  · obtain ⟨hx, e, he, h1⟩ := R1 i hi
    rw [ilv_reg' pe X i (by simp [liftZ] at hx; omega) he] at h1
    change O.restrict (F.o (X.reg ⟨0 + i, hx⟩)) _ = _ at h1
    simp only [Nat.zero_add] at h1
    rw [hp.res _ (hR _)] at h1
    exact (Option.some.inj h1).symm
  all_goals
    obtain ⟨hx, e, e₀, e₁, he, he₀, he₁, h1, p1, q1⟩ := S1 j hj
    rw [ilv_sing' pe X j (by simp [liftZ] at hx; omega) he] at h1 p1 q1
    change O.restrict (F.o (X.sing ⟨0 + j, hx⟩)) _ = _ at h1
    change O.pullback (F.m (X.fwd ⟨0 + j, hx⟩)) _ = _ at p1
    change O.pullback (F.m (X.bwd ⟨0 + j, hx⟩)) _ = _ at q1
    simp only [Nat.zero_add] at h1 p1 q1
  · rw [hp.res _ (hS _)] at h1
    exact (Option.some.inj h1).symm
  · have := hp.pb _ (hF ⟨j, by simp [liftZ] at hx; omega⟩)
    rw [hXo.fwd_tgt, p1, Option.some.injEq, Prod.mk.injEq] at this
    exact this.2
  · have := hp.pb _ (hBw ⟨j, by simp [liftZ] at hx; omega⟩)
    rw [hXo.bwd_tgt, q1, Option.some.injEq, Prod.mk.injEq] at this
    exact this.2

include hN hp in
theorem PartOK.down_zz {X : Zigzag L} (hX : VOz F VO VM X) (c p : List Height)
    (hpi : inImg p (peZ pe X)) (hle : leZ P (liftZ F X) c p) : inImg c (peZ pe X) := by
  obtain ⟨hXo, hFo, hR, hS, hF, hBw⟩ := hX
  match c, p, hle with
  | .regular i :: c₀, .regular k :: p₀, hle =>
    obtain ⟨rfl, hi, hle⟩ := hle
    obtain ⟨hk, hp₀⟩ := (inImg_peZ_reg pe X _ p₀).1 hpi
    exact (inImg_peZ_reg pe X _ c₀).2 ⟨hk, hp.down _ (hR _) c₀ p₀ hp₀ hle⟩
  | .regular i :: c₀, .singular t :: p₀, hle =>
    obtain ⟨ht, hp₀⟩ := (inImg_peZ_sing pe X _ p₀).1 hpi
    obtain ⟨ht', (⟨rfl, hrel⟩ | ⟨rfl, hrel⟩)⟩ := hle
    · have := (hp.pre hN (hF ⟨_, ht⟩) c₀).1 ⟨p₀, by rw [hXo.fwd_tgt]; exact hp₀, hrel⟩
      rw [hXo.fwd_src] at this
      exact (inImg_peZ_reg pe X _ c₀).2 ⟨by omega, this⟩
    · have := (hp.pre hN (hBw ⟨t, ht⟩) c₀).1 ⟨p₀, by rw [hXo.bwd_tgt]; exact hp₀, hrel⟩
      rw [hXo.bwd_src] at this
      exact (inImg_peZ_reg pe X _ c₀).2 ⟨by omega, this⟩
  | .singular j :: c₀, .singular t :: p₀, hle =>
    obtain ⟨rfl, hj, hle⟩ := hle
    obtain ⟨hj', hp₀⟩ := (inImg_peZ_sing pe X _ p₀).1 hpi
    exact (inImg_peZ_sing pe X _ c₀).2 ⟨hj, hp.down _ (hS _) c₀ p₀ hp₀ hle⟩
  | [], _, hle => exact hle.elim
  | .regular _ :: _, [], hle => exact hle.elim
  | .singular _ :: _, [], hle => exact hle.elim
  | .singular _ :: _, .regular _ :: _, hle => exact hle.elim

include hN hp in
theorem PartOK.back {m : L.Mor} (hm : VM m) {a c : List Height} (hc : inImg c (pe (L.tgt m)))
    (hr : P.rel (F.m m) a c) : inImg a (pe (L.src m)) :=
  (hp.pre hN hm a).1 ⟨c, hc, hr⟩

include hN hp in
theorem PartOK.forth {m : L.Mor} (hm : VM m) {a : List Height} (ha : inImg a (pe (L.src m))) :
    ∃ c, inImg c (pe (L.tgt m)) ∧ P.rel (F.m m) a c :=
  (hp.pre hN hm a).2 ha

include hN hp in
/-- The preimage of the part of the codomain under a lifted map is the part of the domain. -/
theorem PartOK.img_zz {f : ZMap L} (hf : VMz F VO VM f) (a : List Height) :
    Pre (relZ P (liftZM F f)) (inImg · (peZ pe f.cod)) a ↔ inImg a (peZ pe f.dom) := by
  obtain ⟨hfo, -, ⟨hdo, -, hdR, hdS, hdF, hdB⟩, ⟨hco, -, hcR, hcS, hcF, hcB⟩, hSC, hRC⟩ := hf
  match a with
  | [] =>
    refine ⟨fun ⟨c, _, hr⟩ => ?_, fun h => (inImg_peZ_nil pe _ h).elim⟩
    exact hr.elim
  | .singular j :: a₀ =>
    rw [inImg_peZ_sing]
    constructor
    · rintro ⟨c, hc0, hr0⟩
      match c, hc0, hr0 with
      | .singular t :: c₀, hc', hr' =>
        obtain ⟨hj, rfl, hr⟩ := hr'
        obtain ⟨ht, hc⟩ := (inImg_peZ_sing pe _ _ _).1 hc'
        refine ⟨hj, ?_⟩
        have := hp.back hN (hSC ⟨j, hj⟩) (by rw [hfo.singC_tgt]; exact hc) hr
        rwa [hfo.singC_src] at this
      | .regular _ :: _, _, hr => exact hr.elim
      | [], _, hr => exact hr.elim
    · rintro ⟨hj, ha⟩
      obtain ⟨c₀, hc, hr⟩ := hp.forth hN (hSC ⟨j, hj⟩) (by rw [hfo.singC_src]; exact ha)
      rw [hfo.singC_tgt] at hc
      exact ⟨.singular (f.sing ⟨j, hj⟩).val :: c₀,
        (inImg_peZ_sing pe _ _ _).2 ⟨(f.sing _).isLt, hc⟩, ⟨hj, rfl, hr⟩⟩
  | .regular i :: a₀ =>
    rw [inImg_peZ_reg]
    constructor
    · rintro ⟨c, hc0, hr0⟩
      match c, hc0, hr0 with
      | .regular k :: c₀, hc', hr' =>
        obtain ⟨hk, rfl, hr⟩ := hr'
        obtain ⟨hk', hc⟩ := (inImg_peZ_reg pe _ _ _).1 hc'
        refine ⟨(f.reg _).isLt, ?_⟩
        have := hp.back hN (hRC ⟨k, hk⟩) (by rw [hfo.regC_tgt]; exact hc) hr
        rwa [hfo.regC_src] at this
      | .singular t :: c₀, hc', hr' =>
        obtain ⟨ht, hc⟩ := (inImg_peZ_sing pe _ _ _).1 hc'
        obtain ⟨ht2, hr⟩ := hr'
        rcases hr with ⟨hi, rfl, b, h1, h2⟩ | ⟨j, hj, rfl, rfl, b, h1, h2⟩ |
          ⟨hr, b, h1, h2⟩ | ⟨hr, b, h1, h2⟩
        · have hb := hp.back hN (hSC ⟨i, hi⟩) (by rw [hfo.singC_tgt]; exact hc) h2
          rw [hfo.singC_src, ← hdo.fwd_tgt] at hb
          have := hp.back hN (hdF ⟨i, hi⟩) hb h1
          rw [hdo.fwd_src] at this
          exact ⟨Nat.lt_succ_of_lt hi, this⟩
        · have hb := hp.back hN (hSC ⟨j, hj⟩) (by rw [hfo.singC_tgt]; exact hc) h2
          rw [hfo.singC_src, ← hdo.bwd_tgt] at hb
          have := hp.back hN (hdB ⟨j, hj⟩) hb h1
          rw [hdo.bwd_src] at this
          exact ⟨Nat.succ_lt_succ hj, this⟩
        · have hb := hp.back hN (hcF ⟨t, ht⟩) (by rw [hco.fwd_tgt]; exact hc) h2
          rw [hco.fwd_src, ← hfo.regC_tgt] at hb
          have := hp.back hN (hRC _) hb h1
          rw [hfo.regC_src] at this
          subst hr
          exact ⟨(f.reg _).isLt, this⟩
        · have hb := hp.back hN (hcB ⟨t, ht⟩) (by rw [hco.bwd_tgt]; exact hc) h2
          rw [hco.bwd_src, ← hfo.regC_tgt] at hb
          have := hp.back hN (hRC _) hb h1
          rw [hfo.regC_src] at this
          subst hr
          exact ⟨(f.reg _).isLt, this⟩
      | [], _, hr => exact hr.elim
    · rintro ⟨hi, ha⟩
      by_cases hlt : i < f.dom.len
      · have ha' : inImg a₀ (pe (L.src (f.dom.fwd ⟨i, hlt⟩))) := by
          rw [hdo.fwd_src]; exact ha
        obtain ⟨b, hb, h1⟩ := hp.forth hN (hdF ⟨i, hlt⟩) ha'
        rw [hdo.fwd_tgt, ← hfo.singC_src] at hb
        obtain ⟨c₀, hc, h2⟩ := hp.forth hN (hSC ⟨i, hlt⟩) hb
        rw [hfo.singC_tgt] at hc
        exact ⟨.singular (f.sing ⟨i, hlt⟩).val :: c₀,
          (inImg_peZ_sing pe _ _ _).2 ⟨(f.sing _).isLt, hc⟩,
          ⟨(f.sing _).isLt, Or.inl ⟨hlt, rfl, b, h1, h2⟩⟩⟩
      · have hi' : i = f.dom.len := by omega
        subst hi'
        have hl : f.reg (Fin.last f.cod.len) = Fin.last f.dom.len := by
          rw [hfo.reg_eq, regDual_last]
        have ha' : inImg a₀ (pe (L.src (f.regC (Fin.last f.cod.len)))) := by
          rw [hfo.regC_src, hl]; exact ha
        obtain ⟨c₀, hc, h2⟩ := hp.forth hN (hRC _) ha'
        rw [hfo.regC_tgt] at hc
        exact ⟨.regular f.cod.len :: c₀, (inImg_peZ_reg pe _ _ _).2 ⟨Nat.lt_succ_self _, hc⟩,
          ⟨Nat.lt_succ_self _, congrArg Fin.val hl, h2⟩⟩

include hP hN hB hp in
/-- A part pulls back along a lifted map to the part of the source, with the lifted restricted
map. -/
theorem PartOK.pb_zz {f : ZMap L} (hf : VMz F VO VM f) :
    pullbackZ O (liftZM F f) (peZ pe f.cod) = some (peZ pe f.dom, liftZM R f) := by
  have hg : goodZ P (liftZM F f).cod (.win 0 f.cod.len (ilv pe f.cod)) := hp.good_zz hN hf.2.2.2.1
  have hgd := hp.good_zz hN hf.2.2.1
  have hlf := hf.2.1
  obtain ⟨⟨E', g⟩, hr, hgE, himg⟩ := pullbackZ_spec hP hN hlf hg
  have hE : E' = peZ pe f.dom :=
    goodZ_uniq hB.ne hB.uniq hgE hgd fun a => (himg a).trans (hp.img_zz hN hf a)
  subst hE
  refine hr.trans (congrArg some (Prod.ext rfl ?_))
  dsimp only
  obtain ⟨hlo, hhi, D, -, -, -, hX', hY', -, -, hreg, -, hS, hR⟩ :=
    pullbackZ_sem hP hN hB.uniq hlf hg hr
  obtain ⟨hfo, -, hdV, hcV, hSC, hRC⟩ := hf
  have hd : g.dom = liftZ R f.dom := by
    have := hp.res_zz hN hB hdV
    rw [show (liftZM F f).dom = liftZ F f.dom from rfl, this, Option.some.injEq] at hX'
    exact hX'.symm
  have hc : g.cod = liftZ R f.cod := by
    have := hp.res_zz hN hB hcV
    rw [show (liftZM F f).cod = liftZ F f.cod from rfl] at hY'
    rw [show (Emb.win 0 f.cod.len (ilv pe f.cod)) = peZ pe f.cod from rfl, this,
      Option.some.injEq] at hY'
    exact hY'.symm
  have h0 : ((liftZM F f).reg ⟨0, hlo⟩).val = 0 := by
    show (f.reg 0).val = 0
    rw [hfo.reg_eq, regDual_zero]; rfl
  have hs : ∀ j : Fin g.dom.len, ∃ hj : j.val < f.dom.len, (g.sing j).val = (f.sing ⟨j, hj⟩).val ∧
      g.singC j = R.m (f.singC ⟨j, hj⟩) := by
    intro j
    obtain ⟨hp', e₀, e₁, hsing, he₀, -, hpb⟩ := hS j
    simp only [h0, Nat.zero_add] at hp' hsing hpb
    refine ⟨hp', hsing.symm, ?_⟩
    have hgs : (g.sing j).val < f.cod.len := by rw [← hsing]; exact (f.sing _).isLt
    rw [ilv_sing' pe f.cod _ hgs he₀] at hpb
    have := hp.pb _ (hSC ⟨j, hp'⟩)
    rw [hfo.singC_tgt, hfo.singC_src] at this
    have e1 : (⟨(g.sing j).val, hgs⟩ : Fin f.cod.len) = f.sing ⟨j, hp'⟩ := Fin.ext hsing.symm
    rw [e1] at hpb
    change O.pullback (F.m (f.singC ⟨j, hp'⟩)) _ = _ at hpb
    rw [hpb, Option.some.injEq, Prod.mk.injEq] at this
    exact this.2
  refine zmap_ext_dual hd hc (fun j => (hs j).2.1 ▸ rfl) (fun j => (hs j).2.2) hreg hfo.reg_eq
    (fun k => ?_)
  obtain ⟨hk, e₀, e₁, -, he₀, -, hpb⟩ := hR k
  simp only [Nat.zero_add] at hk hpb
  rw [ilv_reg' pe f.cod _ hk he₀] at hpb
  change O.pullback (F.m (f.regC ⟨k, hk⟩)) _ = _ at hpb
  have := hp.pb _ (hRC ⟨k, hk⟩)
  rw [hfo.regC_tgt, hpb, Option.some.injEq, Prod.mk.injEq] at this
  exact this.2

include hP hN hB hp in
/-- Parts lift one level up. -/
theorem PartOK.zz : PartOK O.zz P.zz F.zz R.zz (peZ pe) (VOz F VO VM) (VMz F VO VM) where
  okO _ hX := hX.2.1
  okM _ hf := hf.2.1
  vsrc _ hf := hf.2.2.1
  vtgt _ hf := hf.2.2.2.1
  src _ _ := rfl
  tgt _ _ := rfl
  good _ hX := hp.good_zz hN hX
  res _ hX := hp.res_zz hN hB hX
  pb _ hf := hp.pb_zz hP hN hB hf
  down _ hX c p hpi hle := hp.down_zz hN hX c p hpi hle

end Zz


/-! ## The tower: lifting through every level above a base level

The operations are families over all levels, which are lifts above the base level `m`. This
keeps every level index of the form `n`, as decoding produces it. -/

section Tower

variable {B : Level}

/-- A family of operations, side conditions and one part, that lift above level `m`. -/
structure Tower (B : Level) (m : Nat) where
  F : (n : Nat) → LOp (B.iter n)
  VO : (n : Nat) → (B.iter n).Obj → Prop
  VM : (n : Nat) → (B.iter n).Mor → Prop
  hF : ∀ n, m ≤ n → F (n + 1) = (F n).zz
  hVO : ∀ n, m ≤ n → VO (n + 1) = VOz (F n) (VO n) (VM n)
  hVM : ∀ n, m ≤ n → VM (n + 1) = VMz (F n) (VO n) (VM n)

/-- A part of a tower: a restriction and an embedding at every level, lifting above `m`. -/
structure TPart {m : Nat} (T : Tower B m) where
  R : (n : Nat) → LOp (B.iter n)
  pe : (n : Nat) → (B.iter n).Obj → Emb
  hR : ∀ n, m ≤ n → R (n + 1) = (R n).zz
  hpe : ∀ n, m ≤ n → pe (n + 1) = peZ (pe n)

/-- Parts lift to every level above. -/
theorem TPart.ok (hL : Lawful B) {m : Nat} {T : Tower B m} (Pt : TPart T)
    (hp : PartOK (NbOps.iter B m) (PtOps.iter B m) (T.F m) (Pt.R m) (Pt.pe m) (T.VO m) (T.VM m))
    (n : Nat) (hn : m ≤ n) :
    PartOK (NbOps.iter B n) (PtOps.iter B n) (T.F n) (Pt.R n) (Pt.pe n) (T.VO n) (T.VM n) := by
  induction n, hn using Nat.le_induction with
  | base => exact hp
  | succ n hn ih =>
    rw [T.hF n hn, Pt.hR n hn, Pt.hpe n hn, T.hVO n hn, T.hVM n hn]
    exact ih.zz (PtBnd.iter B n) (NbBnd.iter B n) (PbBnd.iter hL n)

/-- Covering parts cover at every level above. -/
theorem Tower.cover {m : Nat} (T : Tower B m) {ι : Type} (Pt : ι → TPart T)
    (hc : ∀ X, T.VO m X → ∀ p, (PtOps.iter B m).le ((T.F m).o X) p p →
      ∃ i, inImg p ((Pt i).pe m X))
    (n : Nat) (hn : m ≤ n) :
    ∀ X, T.VO n X → ∀ p, (PtOps.iter B n).le ((T.F n).o X) p p → ∃ i, inImg p ((Pt i).pe n X) := by
  induction n, hn using Nat.le_induction with
  | base => exact hc
  | succ n hn ih =>
    intro X hX p hp
    rw [T.hVO n hn] at hX
    rw [T.hF n hn] at hp
    obtain ⟨i, hi⟩ := cover_zz (pe := fun i => (Pt i).pe n) ih hX p hp
    exact ⟨i, by rw [(Pt i).hpe n hn]; exact hi⟩

end Tower

end Diagram.Typing
