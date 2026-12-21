module

public import Diagram.Theory.Normalize.DenseLawful
public import Diagram.Theory.Normalize.Total
public import Diagram.Theory.Normalize.DecideOK

/-!
# Diagram.Theory.Normalize.ZBundle — dense bundles over a general base

A **dense bundle** `E : ZBundle G M` over a presented base `G : Graph` has a zigzag
`E.fib b` in `M` over every element `b` and a dense HRV zigzag map `E.map a` in `M`
over every generating arrow `a`, typed `E.fib (G.src a) → E.fib (G.tgt a)`
(`ZBundle.Typed`, implied by validity `ZBundle.OK`).  A dense 2-diagram is a dense bundle
over the base interval (`Dense.toZB`, over `Graph.interval`).

* `toO E hE`: the underlying open bundle (fibre lengths and singular maps), and
  `X E`: the fibre labels `ofZigzag (E.fib b)`.
* **Stage 1 over the fixed base**: a top coarsening is any `BCoarsening (E.toO hE) E.X`;
  there are no pins.  Its coarse fibres and maps are `czOf c` and `coarseMapOf c`
  (coarse singular map, its Wraith dual, the fine components at retained singulars and
  representative regulars), assembled in `nfOf c : ZBundle G M`.  `stage1 E hE` is
  `normalizeB`, and `nf E hE := nfOf (stage1 E hE)`.
* **`nfOf_ok`**: over a lawful level, every top coarsening of a valid dense bundle gives a
  valid dense bundle.  The proof uses only forward closure of the retained family and
  `regC_eq_of_triv`; the base is arbitrary.
* Identity coarse maps: `FineId`, `fineId_of_eq_id`, `eq_id_of_fineId` move "the coarse map
  over `a` is an identity" between coarse and fine data.
* **Interval instance**: `Dense.toZB D` has `toO = (toTower2 D hT).bundle`, `czOf`,
  `coarseMapOf`, `nfOf` agreeing with `Dense.czOf`, `Dense.coarseMapOf`, `Dense.nfOf`
  definitionally (`Dense.coarseMapOf_eq_zb` and friends).
-/

@[expose] public section

namespace Diagram.Theory.Normalize

open Diagram.Theory.Shape LInt Relative

/-- A **dense bundle** over a presented base: a zigzag over every element and a dense
zigzag map over every generating arrow. -/
structure ZBundle (G : Graph) (M : Level) where
  fib : Fin G.n → Zigzag M
  map : Fin G.na → ZMap M

namespace ZBundle

variable {G : Graph} {M L : Level}

/-- The maps are typed by the fibres over the ends of their arrows. -/
structure Typed (E : ZBundle G M) : Prop where
  dom : ∀ a, (E.map a).dom = E.fib (G.src a)
  cod : ∀ a, (E.map a).cod = E.fib (G.tgt a)

/-- **Validity** of a dense bundle: valid fibres, valid typed maps.  (Functoriality over
the commuting squares of the base is a separate condition.) -/
structure OK (E : ZBundle G M) : Prop where
  fib_ok : ∀ b, (E.fib b).OK
  map_ok : ∀ a, (E.map a).OK
  dom : ∀ a, (E.map a).dom = E.fib (G.src a)
  cod : ∀ a, (E.map a).cod = E.fib (G.tgt a)

theorem OK.typed {E : ZBundle G M} (h : E.OK) : E.Typed := ⟨h.dom, h.cod⟩

theorem ok_iff (E : ZBundle G M) : E.OK ↔ (∀ b, (E.fib b).OK) ∧ (∀ a, (E.map a).OK) ∧
    (∀ a, (E.map a).dom = E.fib (G.src a)) ∧ ∀ a, (E.map a).cod = E.fib (G.tgt a) :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩⟩

instance [DecidableEq M.Obj] [DecidableEq M.Mor] [DecidablePred M.ObjOK] [DecidablePred M.MorOK]
    (E : ZBundle G M) : Decidable E.OK :=
  decidable_of_iff _ (ok_iff E).symm

/-- The underlying open bundle: fibre lengths and singular maps. -/
def toO (E : ZBundle G M) (hE : E.Typed) : OBundle where
  n := G.n
  len b := (E.fib b).len
  na := G.na
  src := G.src
  tgt := G.tgt
  sing a j := Fin.cast (congrArg Zigzag.len (hE.cod a))
    ((E.map a).sing (Fin.cast (congrArg Zigzag.len (hE.dom a)).symm j))

/-- The fibre labels. -/
def X (E : ZBundle G M) (hE : E.Typed) : (E.toO hE).Labels M := fun b => ofZigzag (E.fib b)

/-- Coarsenings of the top bundle over the fixed base (no pins). -/
abbrev Coarsening (E : ZBundle G M) (hE : E.Typed) : Type := BCoarsening (E.toO hE) (E.X hE)

section Coarse
variable {E : ZBundle G M} {hE : E.Typed}

/-- The coarse fibre of a top coarsening. -/
def czOf (c : E.Coarsening hE) (b : Fin G.n) : Zigzag M := (c.fib b).tgt.toZigzag

/-- The coarse map of a top coarsening over a base arrow: the coarse singular map, its
Wraith dual, the fine components at retained singulars and representative regulars. -/
def coarseMapOf (c : E.Coarsening hE) (a : Fin G.na) : ZMap M where
  dom := czOf c (G.src a)
  cod := czOf c (G.tgt a)
  sing := c.coarseSing a
  reg := regDual (c.coarseSing a)
  singC j' := (E.map a).singC (Fin.cast (congrArg Zigzag.len (hE.dom a)).symm (c.back _ j'))
  regC i' := (E.map a).regC (Fin.cast (congrArg (fun Z => Z.len + 1) (hE.cod a)).symm
    ⟨(sec (c.fib (G.tgt a)).map (rPos i')).val / 2, by
      have := (sec (c.fib (G.tgt a)).map (rPos i')).isLt
      have e : (E.toO hE).len (G.tgt a) = (E.fib (G.tgt a)).len := rfl
      omega⟩)

/-- The coarse dense bundle of a top coarsening. -/
def nfOf (c : E.Coarsening hE) : ZBundle G M := ⟨czOf c, coarseMapOf c⟩

theorem typed_nfOf (c : E.Coarsening hE) : (nfOf c).Typed := ⟨fun _ => rfl, fun _ => rfl⟩

theorem ofZigzag_czOf (c : E.Coarsening hE) (b : Fin G.n) :
    pull (c.fib b).map (ofZigzag (czOf c b)) = ofZigzag (E.fib b) :=
  (congrArg (pull (c.fib b).map) (ofZigzag_toZigzag _)).trans (c.fib b).pull_eq

theorem czOf_ok (c : E.Coarsening hE) (b : Fin G.n) (hb : (E.fib b).OK) : (czOf c b).OK := by
  have := ok_of_pull_eq (c.fib b).isCoarsening (ofZigzag_czOf c b) hb
  exact (toZigzag_ofZigzag (czOf c b)) ▸ this

theorem czOf_sing_rIdx (c : E.Coarsening hE) (b : Fin G.n) (j : Fin (E.fib b).len)
    (hj : ret (c.fib b).map j = true) : (czOf c b).sing (rIdx _ j hj) = (E.fib b).sing j := by
  show (c.fib b).tgt.obj (sPos (rIdx _ j hj)) = _
  calc (c.fib b).tgt.obj (sPos (rIdx _ j hj)) = (c.fib b).tgt.obj ((c.fib b).map (sPos j)) :=
        congrArg _ (sPos_rIdx _ j hj)
    _ = (ofZigzag (E.fib b)).obj (sPos j) :=
        congrArg (fun Y => LInt.obj Y (sPos j)) (c.fib b).pull_eq
    _ = (E.fib b).sing j := ofZigzag_obj_sPos _ j

theorem czOf_reg_of_map (c : E.Coarsening hE) (b : Fin G.n) (i : Fin ((E.fib b).len + 1))
    (i' : Fin ((czOf c b).len + 1)) (h : (c.fib b).map (rPos i) = rPos i') :
    (czOf c b).reg i' = (E.fib b).reg i := by
  show (c.fib b).tgt.obj (rPos i') = _
  calc (c.fib b).tgt.obj (rPos i') = (c.fib b).tgt.obj ((c.fib b).map (rPos i)) :=
        congrArg _ h.symm
    _ = (ofZigzag (E.fib b)).obj (rPos i) :=
        congrArg (fun Y => LInt.obj Y (rPos i)) (c.fib b).pull_eq
    _ = (E.fib b).reg i := ofZigzag_obj_rPos _ i

theorem coarseMapOf_singC_rIdx (c : E.Coarsening hE) (a : Fin G.na)
    (j : Fin (E.fib (G.src a)).len) (hj : ret (c.fib (G.src a)).map j = true) :
    (coarseMapOf c a).singC (rIdx _ j hj) =
      (E.map a).singC (Fin.cast (congrArg Zigzag.len (hE.dom a)).symm j) := by
  show (E.map a).singC (Fin.cast _ (c.back _ (rIdx _ j hj))) = _
  erw [c.back_rIdx _ j hj]
  rfl

theorem coarseMapOf_sing_rIdx (c : E.Coarsening hE) (a : Fin G.na)
    (j : Fin (E.fib (G.src a)).len) (hj : ret (c.fib (G.src a)).map j = true) :
    (coarseMapOf c a).sing (rIdx _ j hj) = rIdx _ ((E.toO hE).sing a j) (c.closed a j hj) :=
  c.coarseSing_rIdx a j hj

theorem coarseMapOf_regC (c : E.Coarsening hE) (a : Fin G.na)
    (i' : Fin ((czOf c (G.tgt a)).len + 1)) :
    ∃ i : Fin ((E.fib (G.tgt a)).len + 1), (c.fib (G.tgt a)).map (rPos i) = rPos i' ∧
      (coarseMapOf c a).regC i' =
        (E.map a).regC (Fin.cast (congrArg (fun Z => Z.len + 1) (hE.cod a)).symm i) :=
  ⟨_, rep_spec (c.fib (G.tgt a)).isCoarsening i', rfl⟩

end Coarse

/-! ## Validity of every top coarsening over a lawful level -/

section Valid
variable (hL : Lawful L) {E : ZBundle G L} (hE : E.OK)
include hL hE

/-- **Regular components are constant across a deleted target singular**: the target pin
condition holds for every top coarsening, by the laws. -/
theorem regC_const (c : E.Coarsening hE.typed) (a : Fin G.na) (i : Fin (E.fib (G.tgt a)).len)
    (hi : ret (c.fib (G.tgt a)).map i = false) :
    (E.map a).regC (Fin.cast (congrArg (fun Z => Z.len + 1) (hE.cod a)).symm i.castSucc) =
      (E.map a).regC (Fin.cast (congrArg (fun Z => Z.len + 1) (hE.cod a)).symm i.succ) := by
  refine regC_eq_of_triv_cast hL (hE.map_ok a) (hE.dom a) (hE.cod a) i
    (Dense.triv_of_del (c.fib (G.tgt a)) hi) fun j hj => Dense.triv_of_del (c.fib (G.src a)) ?_
  cases h : ret (c.fib (G.src a)).map j
  · rfl
  · have e : (E.toO hE.typed).sing a j = i := hj
    have h2 : ret (c.fib (G.tgt a)).map ((E.toO hE.typed).sing a j) = true := c.closed a j h
    rw [e] at h2
    exact absurd (h2.symm.trans hi) (by decide)

/-- **The coarse maps of any top coarsening are valid**, over a lawful level. -/
theorem coarseMapOf_ok (c : E.Coarsening hE.typed) (a : Fin G.na) : (coarseMapOf c a).OK := by
  refine desc_ok_cast (hE.map_ok a) (hE.dom a) (hE.cod a)
    (c.fib (G.src a)).isCoarsening (c.fib (G.tgt a)).isCoarsening
    (ofZigzag_czOf c _) (ofZigzag_czOf c _) ?_ rfl (fun j hj => coarseMapOf_singC_rIdx c a j hj)
    (fun i' => coarseMapOf_regC c a i') (fun i hi => regC_const hL hE c a i hi)
  intro j hj
  exact (congrArg sPos (c.coarseSing_rIdx a j hj)).trans (sPos_rIdx _ _ _)

/-- **Every top coarsening of a lawful valid dense bundle gives a valid dense bundle.** -/
theorem nfOf_ok (c : E.Coarsening hE.typed) : (nfOf c).OK where
  fib_ok b := czOf_ok c b (hE.fib_ok b)
  map_ok a := coarseMapOf_ok hL hE c a
  dom _ := rfl
  cod _ := rfl

end Valid

/-! ## Coarse maps that are identities -/

section Id
variable {E : ZBundle G M} {hE : E.Typed}

/-- Fine form of "the coarse map over `a` is an identity": identity components at the
retained source singulars, identity regular components everywhere. -/
def FineId (c : E.Coarsening hE) (a : Fin G.na) : Prop :=
  (∀ j, ret (c.fib (G.src a)).map j = true →
    (E.map a).singC (Fin.cast (congrArg Zigzag.len (hE.dom a)).symm j) =
      M.id ((E.fib (G.src a)).sing j)) ∧
  ∀ i : Fin ((E.fib (G.tgt a)).len + 1),
    (E.map a).regC (Fin.cast (congrArg (fun Z => Z.len + 1) (hE.cod a)).symm i) =
      M.id ((E.fib (G.tgt a)).reg i)

/-- A coarse map between equal coarse fibres with the identity singular map and identity
fine data is an identity. -/
theorem eq_id_of_fineId (c : E.Coarsening hE) (a : Fin G.na)
    (hc : czOf c (G.tgt a) = czOf c (G.src a))
    (hs : ∀ j, (c.coarseSing a j).val = j.val) (hF : FineId c a) :
    coarseMapOf c a = ZMap.id (coarseMapOf c a).dom := by
  refine (ZMap.eq_id_iff _).mpr ⟨hc, hs, fun i => ?_, fun j' => ?_, fun i' => ?_⟩
  · have hn : (c.fib (G.src a)).m = (c.fib (G.tgt a)).m := congrArg Zigzag.len hc.symm
    have := regDual_val_congr (c.coarseSing a) (fun j : Fin (c.fib (G.tgt a)).m => j) hn
      (fun j => by rw [hs]; rfl) i i rfl
    rw [regDual_id] at this
    exact this
  · have hb := c.ret_back (G.src a) j'
    show (E.map a).singC (Fin.cast _ (c.back _ j')) = M.id ((czOf c (G.src a)).sing j')
    have e2 : rIdx (c.fib (G.src a)).map (c.back (G.src a) j') hb = j' := c.rIdx_back _ j'
    have := czOf_sing_rIdx c (G.src a) _ hb
    exact (hF.1 _ hb).trans (congrArg M.id (this.symm.trans (congrArg (czOf c (G.src a)).sing e2)))
  · obtain ⟨i, hi, e⟩ := coarseMapOf_regC c a i'
    rw [e, hF.2 i]
    exact congrArg M.id (czOf_reg_of_map c _ i i' hi).symm

end Id

section IdLawful
variable (hL : Lawful L) {E : ZBundle G L} (hE : E.OK)
include hL hE

/-- If a coarse map is an identity, its fine data are identities. -/
theorem fineId_of_eq_id (c : E.Coarsening hE.typed) (a : Fin G.na)
    (h : coarseMapOf c a = ZMap.id (coarseMapOf c a).dom) : FineId c a := by
  obtain ⟨-, -, -, hsc, hrc⟩ := (ZMap.eq_id_iff _).mp h
  refine ⟨fun j hj => ?_, fun i => ?_⟩
  · rw [← coarseMapOf_singC_rIdx c a j hj, hsc]
    exact congrArg L.id (czOf_sing_rIdx c (G.src a) j hj)
  · obtain ⟨i', hi'⟩ := Dense.exists_map_rPos (c.fib (G.tgt a)).isCoarsening i
    obtain ⟨i₀, h₀, e₀⟩ := coarseMapOf_regC c a i'
    rw [Dense.regC_eq_of_collapse_cast (hE.cod a) (c.fib (G.tgt a)).isCoarsening
      (fun u hu => regC_const hL hE c a u hu) (hi'.trans h₀.symm), ← e₀]
    exact (hrc i').trans (congrArg L.id (czOf_reg_of_map c _ i i' hi'))

end IdLawful

/-! ## Stage 1 -/

section Stage1
variable [DecidableEq M.Obj] [DecidableEq M.Mor] (E : ZBundle G M) (hE : E.Typed)

/-- **Stage 1**: the fixed-base normal form of the top bundle (no pins). -/
def stage1 : E.Coarsening hE := normalizeB (E.toO hE) (E.X hE)

/-- The stage-1 normal form of a dense bundle over its fixed base. -/
def nf : ZBundle G M := nfOf (E.stage1 hE)

/-- Every top coarsening retains the stage-1 family. -/
theorem stage1_le (c : E.Coarsening hE) (b : Fin G.n) (j : Fin (E.fib b).len)
    (h : (E.stage1 hE).ret b j = true) : c.ret b j = true := by
  have h := (congrFun (congrFun (ret_normalizeB (E.toO hE) (E.X hE)) b) j).symm.trans h
  obtain ⟨hc, hs⟩ := retFamily_feasible c
  exact (E.toO hE).closureFam_least (E.X hE) c.ret hc hs b j h

end Stage1

theorem nf_ok [DecidableEq L.Obj] [DecidableEq L.Mor] (hL : Lawful L) {E : ZBundle G L}
    (hE : E.OK) : (E.nf hE.typed).OK := nfOf_ok hL hE _

end ZBundle

/-! ## The interval instance -/

/-- The base interval with `K` singulars: positions, and the incidences
`2J : r_J → s_J`, `2J+1 : r_{J+1} → s_J`. -/
def Graph.interval (K : ℕ) : Graph := ⟨2 * K + 1, 2 * K, arrSrc, arrTgt⟩

namespace Dense

variable {L : Level}

/-- A dense 2-diagram as a dense bundle over its base interval. -/
def toZB (D : D2 L) : ZBundle (Graph.interval D.len) L := ⟨fib D, arrMap D⟩

theorem toZB_typed {D : D2 L} (hT : Typed D) : (toZB D).Typed := ⟨arrMap_dom hT, arrMap_cod hT⟩

theorem toZB_ok {D : D2 L} (hD : D.OK) : (toZB D).OK :=
  ⟨fib_ok hD, arrMap_ok hD, arrMap_dom (Typed.of_ok hD), arrMap_cod (Typed.of_ok hD)⟩

theorem toO_toZB (D : D2 L) (hT : Typed D) : (toZB D).toO (toZB_typed hT) = (toTower2 D hT).bundle :=
  rfl

theorem X_toZB (D : D2 L) (hT : Typed D) : (toZB D).X (toZB_typed hT) = (toTower2 D hT).X := rfl

variable {D : D2 L} {hT : Typed D}

theorem czOf_eq_zb (c : BCoarsening (toTower2 D hT).bundle (toTower2 D hT).X) (p : Pos D.len) :
    czOf c p = ZBundle.czOf (E := toZB D) (hE := toZB_typed hT) c p := rfl

theorem coarseMapOf_eq_zb (c : BCoarsening (toTower2 D hT).bundle (toTower2 D hT).X)
    (a : Fin (2 * D.len)) :
    coarseMapOf c a = ZBundle.coarseMapOf (E := toZB D) (hE := toZB_typed hT) c a := rfl

/-- The coarsened dense 2-diagram of a top coarsening is the coarsened dense bundle, read
back as a zigzag of zigzags. -/
theorem nfOf_eq_zb (c : BCoarsening (toTower2 D hT).bundle (toTower2 D hT).X) :
    toZB (nfOf c) = ZBundle.nfOf (E := toZB D) (hE := toZB_typed hT) c := by
  show (⟨fib (nfOf c), arrMap (nfOf c)⟩ : ZBundle (Graph.interval D.len) L) =
    ⟨czOf c, coarseMapOf c⟩
  congr 1
  · funext p
    unfold fib
    by_cases h : p.val % 2 = 0
    · simp only [h, ↓reduceDIte]; exact congrArg (czOf c) (Fin.ext (by show 2 * (p.val / 2) = p.val; omega))
    · simp only [h, ↓reduceDIte]; exact congrArg (czOf c) (Fin.ext (by show 2 * (p.val / 2) + 1 = p.val; omega))
  · funext a
    unfold arrMap
    by_cases h : a.val % 2 = 0
    · simp only [h, ↓reduceIte]; exact congrArg (coarseMapOf c) (Fin.ext (by simp only; omega))
    · simp only [h, ↓reduceIte]; exact congrArg (coarseMapOf c) (Fin.ext (by simp only; omega))

end Dense

end Diagram.Theory.Normalize
