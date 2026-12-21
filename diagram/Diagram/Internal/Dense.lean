module

public import Diagram.Internal.Cell
public import Diagram.Theory.Shape.DenseSparse

/-!
# Diagram.Internal.Dense — the sparse checker against the dense model, one level

Two one-level agreement theorems between the sparse codes of `Diagram.Core` and the dense
model of `Diagram.Theory.Shape`.

**Diagrams.**  A level of operations `o : LevelOps D R` is read as a `Level` (`opsLevel o`):
objects are codes, morphisms are triples `(a, r, b)` and a morphism is valid when the
checker accepts `r` out of `a` with codomain `b`.  `walk_ok_iff` says: the successor-level
diagram check (`checkD` of the source, then `walkCheck` of the cospans) succeeds iff the
slices exist and form a valid dense zigzag (`Zigzag.OK`) over `opsLevel o`.  The only
assumption on `o` is `FwdSound`, which holds at every level of `ops sig`; `check_iff_dense`
is the instance for `Diag.check`.

**Composition.**  `segMap` is the singular map of a segment list (the target height of
each source height).  `mergeSegs_segMap` says the merged segments of `f ≫ g` have the
composite singular map, and `compS_bodiesMap` transports this to the dense bodies
(`bodiesMap`, i.e. `denseMap` of `DenseSparse`): the dense singular map of the sparse
composite is the composite of the dense singular maps, as in `ZMap.comp`.  The singular
witnesses of the composite are lower-level composites `o.comp` by construction
(`blockSing`/`segSing`).

`CodOK` holds at every level of `ops sig` (`Diagram.Internal.Cod`), which makes the
`Zigzag.OK` equivalence unconditional (`check_iff_zigzag`).  Not covered: the statement that
`checkR` on cones is equivalent to `ZMap.OK` of the dense map (the cone equations against
`left`/`right`/`inner`/`empty`).
-/

@[expose] public section

namespace Diagram.Internal

open Diagram.Core Diagram.Theory.Shape

variable {D R : Type} (o : LevelOps D R)

/-! ## Diagrams: walking cospans is dense zigzag validity -/

/-- The operational level of `o`: morphisms are checked triples. -/
def opsLevel : Level where
  Obj := D
  Mor := D × R × D
  src m := m.1
  tgt m := m.2.2
  id a := (a, o.idR, a)
  comp f g := (f.1, (match o.comp f.1 f.2.1 g.2.1 with | .ok r => r | .error _ => o.idR), g.2.2)
  ObjOK a := o.checkD a = .ok ()
  MorOK m := o.checkR m.2.1 m.1 = .ok m.2.2

/-- The dense zigzag of a slice list `r₀ s₀ r₁ … r_k` and its cospans. -/
def denseZigzag [Inhabited D] (sl : List D) (cs : List (Cospan R)) : Zigzag (opsLevel o) where
  len := cs.length
  reg i := sl.getD (2 * i.val) default
  sing i := sl.getD (2 * i.val + 1) default
  fwd i := (sl.getD (2 * i.val) default, cs[i].fwd, sl.getD (2 * i.val + 1) default)
  bwd i := (sl.getD (2 * (i.val + 1)) default, cs[i].bwd, sl.getD (2 * i.val + 1) default)

/-- List-level dense validity of a slice list. -/
structure SliceOK [Inhabited D] (sl : List D) (cs : List (Cospan R)) : Prop where
  reg_ok : ∀ i, i ≤ cs.length → o.checkD (sl.getD (2 * i) default) = .ok ()
  fwd_ok : ∀ (i : Nat) (h : i < cs.length),
    o.checkR cs[i].fwd (sl.getD (2 * i) default) = .ok (sl.getD (2 * i + 1) default)
  bwd_ok : ∀ (i : Nat) (h : i < cs.length),
    o.checkR cs[i].bwd (sl.getD (2 * (i + 1)) default) = .ok (sl.getD (2 * i + 1) default)

variable {o}

/-- Codomains of checked rewrites out of valid objects are valid.  Needed only to see the
singular slices of a walk as valid objects (the walk itself does not re-check them). -/
def CodOK (o : LevelOps D R) : Prop :=
  ∀ r a b, o.checkD a = .ok () → o.checkR r a = .ok b → o.checkD b = .ok ()

theorem sliceOK_of_zigzag_ok [Inhabited D] {sl : List D} {cs : List (Cospan R)}
    (h : (denseZigzag o sl cs).OK) : SliceOK o sl cs :=
  ⟨fun i hi => h.reg_ok ⟨i, by simp [denseZigzag]; omega⟩,
    fun i hi => h.fwd_ok ⟨i, hi⟩, fun i hi => h.bwd_ok ⟨i, hi⟩⟩

theorem zigzag_ok_of_sliceOK [Inhabited D] (hc : CodOK o) {sl : List D} {cs : List (Cospan R)}
    (h : SliceOK o sl cs) : (denseZigzag o sl cs).OK :=
  ⟨fun i => h.reg_ok i.val (by have := i.isLt; simp [denseZigzag] at this; omega),
    fun i => hc _ _ _ (h.reg_ok i.val (by have := i.isLt; simp [denseZigzag] at this; omega))
      (h.fwd_ok i.val i.isLt),
    fun i => h.fwd_ok i.val i.isLt, fun i => h.bwd_ok i.val i.isLt,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem slicesAux_head [Inhabited D] {r : D} {cs : List (Cospan R)} {sl : List D}
    (h : slicesAux o r cs = .ok sl) : sl.getD 0 default = r := by
  cases cs with
  | nil => simp [slicesAux] at h; subst h; rfl
  | cons c cs =>
    simp only [slicesAux] at h
    obtain ⟨s, -, h⟩ := bind_ok.mp h
    obtain ⟨r', -, h⟩ := bind_ok.mp h
    obtain ⟨t, -, h⟩ := bind_ok.mp h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h; rfl

/-- **The walk checker is list-level dense validity.**  For a well-formed source, the
cospan walk succeeds iff the slices exist and every leg checks between them. -/
theorem walk_ok_iff [Inhabited D] (hf : FwdSound o) (i : Nat) (r : D) (cs : List (Cospan R)) :
    (o.checkD r = .ok () ∧ walkCheck o i r cs = .ok ()) ↔
      ∃ sl, slicesAux o r cs = .ok sl ∧ SliceOK o sl cs := by
  induction cs generalizing i r with
  | nil =>
    constructor
    · rintro ⟨h, -⟩
      exact ⟨[r], rfl, ⟨fun j hj => by simp at hj; subst hj; simpa using h,
        fun j hj => absurd hj (by simp), fun j hj => absurd hj (by simp)⟩⟩
    · rintro ⟨sl, hsl, hok⟩
      simp only [slicesAux, Except.ok.injEq] at hsl
      subst hsl
      exact ⟨by simpa using hok.reg_ok 0 (by simp), rfl⟩
  | cons c cs ih =>
    constructor
    · rintro ⟨hr, h⟩
      simp only [walkCheck] at h
      obtain ⟨s, hs, h1⟩ := bind_ok.mp h
      obtain ⟨r', hr', h2⟩ := bind_ok.mp h1
      obtain ⟨u, hu, h3⟩ := bind_ok.mp h2
      obtain ⟨s', hs', h4⟩ := bind_ok.mp h3
      rw [withCtx_ok] at hs hr' hu hs'
      by_cases hne : s' ≠ s
      · simp [hne, raise, bind, Except.bind] at h4
      · simp only [hne, ite_false] at h4
        have e : s' = s := by simpa using hne
        rw [e] at hs'
        obtain ⟨sl', hsl', hok⟩ := (ih (i + 1) r').mp ⟨by cases u; exact hu, h4⟩
        have hhead := slicesAux_head hsl'
        refine ⟨r :: s :: sl', ?_, ⟨?_, ?_, ?_⟩⟩
        · simp [slicesAux, hf _ _ _ hs, hr', hsl', bind, Except.bind, pure, Except.pure]
        · intro j hj
          cases j with
          | zero => exact hr
          | succ j =>
            have := hok.reg_ok j (by simp at hj; omega)
            exact this
        · intro j hj
          cases j with
          | zero => exact hs
          | succ j =>
            have := hok.fwd_ok j (by simp at hj; omega)
            exact this
        · intro j hj
          cases j with
          | zero => show o.checkR c.bwd (sl'.getD 0 default) = _; rw [hhead]; exact hs'
          | succ j =>
            have := hok.bwd_ok j (by simp at hj; omega)
            exact this
    · rintro ⟨sl, hsl, hok⟩
      simp only [slicesAux] at hsl
      obtain ⟨s, hs, hsl⟩ := bind_ok.mp hsl
      obtain ⟨r', hr', hsl⟩ := bind_ok.mp hsl
      obtain ⟨sl', hsl', hsl⟩ := bind_ok.mp hsl
      simp only [pure, Except.pure, Except.ok.injEq] at hsl
      subst hsl
      have hhead := slicesAux_head hsl'
      have h0 : o.checkD r = .ok () := hok.reg_ok 0 (by simp)
      have hf0 : o.checkR c.fwd r = .ok s := hok.fwd_ok 0 (by simp)
      have hb0 : o.checkR c.bwd (sl'.getD 0 default) = .ok s := hok.bwd_ok 0 (by simp)
      rw [hhead] at hb0
      have hok' : SliceOK o sl' cs :=
        ⟨fun j hj => by
            have := hok.reg_ok (j + 1) (by simp; omega)
            exact this,
          fun j hj => by
            have := hok.fwd_ok (j + 1) (by simp; omega)
            exact this,
          fun j hj => by
            have := hok.bwd_ok (j + 1) (by simp; omega)
            exact this⟩
      obtain ⟨hr'ok, hw⟩ := (ih (i + 1) r').mpr ⟨sl', hsl', hok'⟩
      refine ⟨h0, ?_⟩
      simp [walkCheck, withCtx, hf0, hr', hr'ok, hb0, hw, bind, Except.bind]

/-- **The diagram checker matches dense zigzag validity, one level.**  An `(n+1)`-code
checks iff its source checks and its slices form a valid dense zigzag over the
operational level of dimension `n` (the singular slices being valid given `CodOK`). -/
theorem check_iff_dense (sig : Signature) (n : Nat) [Inhabited (Diag n)] (d : Diag (n + 1)) :
    Diag.check sig d = .ok () ↔
      Diag.check sig (Diag.src d) = .ok () ∧
        ∃ sl, Diag.slices sig d = .ok sl ∧ SliceOK (ops sig n) sl (Diag.cospans d) := by
  rw [Diag.check_succ]
  have key := walk_ok_iff (fwdSound_ops sig n) 0 (Diag.src d) (Diag.cospans d)
  have hc : ∀ a : Diag n, Diag.check sig a = (ops sig n).checkD a := by
    intro a; cases n <;> rfl
  constructor
  · intro h
    obtain ⟨u, hu, h⟩ := bind_ok.mp h
    cases u
    exact key.mp ⟨by rw [← hc]; exact hu, h⟩ |>.elim fun sl hsl => ⟨hu, sl, hsl⟩
  · rintro ⟨hs, hsl⟩
    obtain ⟨-, hw⟩ := key.mpr hsl
    simp only [hs, bind, Except.bind]
    exact hw

/-! ## Composition: the sparse composite has the composite singular map -/

section Comp

variable {R : Type}

/-- The singular map of a segment list: the target height of each source height,
counting target heights from `t`. -/
def segMap (t : Nat) : List (Seg R) → List Nat
  | [] => []
  | s :: ss => List.replicate s.width t ++ segMap (t + 1) ss

/-- Composite of singular maps given as lists (`f` then `g`). -/
def composeMap (f g : List Nat) : List Nat := f.map fun j => g.getD j 0

theorem segMap_add (t k : Nat) (s : List (Seg R)) :
    segMap (t + k) s = (segMap t s).map (· + k) := by
  induction s generalizing t with
  | nil => rfl
  | cons x s ih =>
    simp only [segMap, List.map_append, List.map_replicate]
    rw [show t + k + 1 = (t + 1) + k by omega, ih]

theorem length_segMap (t : Nat) (s : List (Seg R)) : (segMap t s).length = segsWidth s := by
  induction s generalizing t with
  | nil => rfl
  | cons x s ih => simp [segMap, segsWidth, ih]

theorem mem_segMap {t x : Nat} {s : List (Seg R)} (h : x ∈ segMap t s) : t ≤ x ∧ x < t + s.length := by
  induction s generalizing t with
  | nil => simp [segMap] at h
  | cons y s ih =>
    simp only [segMap, List.mem_append, List.mem_replicate] at h
    rcases h with ⟨_, rfl⟩ | h
    · simp
    · have := ih h; simp only [List.length_cons]; omega

theorem segMap_append (t : Nat) (a b : List (Seg R)) :
    segMap t (a ++ b) = segMap t a ++ segMap (t + a.length) b := by
  induction a generalizing t with
  | nil => rfl
  | cons x a ih =>
    simp only [List.cons_append, segMap, ih, List.append_assoc, List.length_cons]
    rw [show t + 1 + a.length = t + (a.length + 1) by omega]

theorem segsWidth_append (a b : List (Seg R)) : segsWidth (a ++ b) = segsWidth a + segsWidth b := by
  induction a with
  | nil => simp [segsWidth]
  | cons x a ih => simp only [List.cons_append, segsWidth, ih]; omega

theorem composeMap_append (a b g : List Nat) :
    composeMap (a ++ b) g = composeMap a g ++ composeMap b g := by
  simp [composeMap]

theorem composeMap_low {f : List Nat} {x y : List Nat} (hf : ∀ j ∈ f, j < x.length) :
    composeMap f (x ++ y) = composeMap f x := by
  apply List.map_congr_left
  intro j hj
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (hf j hj)]

theorem composeMap_shift (f : List Nat) (x y : List Nat) :
    composeMap (f.map (· + x.length)) (x ++ y) = composeMap f y := by
  simp only [composeMap, List.map_map]
  apply List.map_congr_left
  intro j _
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]

theorem composeMap_const (f : List Nat) (n t : Nat) (hf : ∀ j ∈ f, j < n) :
    composeMap f (List.replicate n t) = List.replicate f.length t := by
  simp only [composeMap]
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  have := hf _ (List.getElem_mem (l := f) (by simpa using h₁))
  simp [List.getD_eq_getElem?_getD, List.getElem?_replicate, this]

variable {D : Type} (o : LevelOps D R)

/-- **Merging segments composes singular maps.**  If `f ≫ g` merges (out of a domain
whose cospans cover `f`'s source), the merged segments have singular map
`(segMap f) ≫ (segMap g)` and the same total width as `f`. -/
theorem mergeSegs_segMap (sl : List D) (cospans : List (Cospan R)) :
    ∀ (p t : Nat) (fs gs m : List (Seg R)), p + segsWidth fs ≤ cospans.length →
      mergeSegs o sl cospans p fs gs = .ok m →
      segMap t m = composeMap (segMap 0 fs) (segMap t gs) ∧ segsWidth m = segsWidth fs := by
  intro p t fs gs
  induction gs generalizing p t fs with
  | nil =>
    intro m hw h
    cases fs with
    | nil => simp [mergeSegs] at h; subst h; simp [segMap, composeMap, segsWidth]
    | cons f fs => simp [mergeSegs, raise] at h
  | cons g gs ih =>
    intro m hw h
    cases g with
    | keep =>
      cases fs with
      | nil => simp [mergeSegs, raise] at h
      | cons f fs =>
        simp only [mergeSegs] at h
        obtain ⟨rest, hrest, h⟩ := bind_ok.mp h
        simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h
        have hw' : p + f.width + segsWidth fs ≤ cospans.length := by
          simp only [segsWidth] at hw; omega
        obtain ⟨h1, h2⟩ := ih (p + f.width) (t + 1) fs rest hw' hrest
        refine ⟨?_, by simp only [segsWidth, h2]⟩
        simp only [segMap, Seg.width, List.replicate_one, h1, composeMap, List.map_append,
          List.map_replicate]
        rw [show (1 : Nat) = 0 + 1 from rfl, segMap_add 0 1 fs]
        simp [List.map_map, Function.comp_def, List.getD_eq_getElem?_getD]
    | cone b =>
      have hwsplit0 : segsWidth fs = segsWidth (fs.take b.source.length) +
          segsWidth (fs.drop b.source.length) := by
        rw [← segsWidth_append, List.take_append_drop]
      obtain ⟨w, hw0, seg, hseg, rest, hrest, rfl, hlen⟩ :
          ∃ w, w = segsWidth (fs.take b.source.length) ∧ ∃ seg : Seg R, seg.width = w ∧
            ∃ rest, mergeSegs o sl cospans (p + w) (fs.drop b.source.length) gs = .ok rest ∧
              m = seg :: rest ∧ (fs.take b.source.length).length = b.source.length := by
        have hseg : ∀ (src : List (Cospan R)) reg sing,
            src.length = segsWidth (fs.take b.source.length) →
            (if isIdentityBody o { source := src, target := b.target, reg := reg, sing := sing }
              then Seg.keep else Seg.cone
                { source := src, target := b.target, reg := reg, sing := sing }).width =
              segsWidth (fs.take b.source.length) := by
          intro src reg sing hsrc
          split
          · rename_i hid
            simp only [isIdentityBody, isIdBody, Bool.and_eq_true, decide_eq_true_eq] at hid
            have := congrArg List.length hid.1
            simp only [List.length_singleton] at this
            simp only [Seg.width]; omega
          · exact hsrc
        have hsrc : ((cospans.drop p).take (segsWidth (fs.take b.source.length))).length =
            segsWidth (fs.take b.source.length) := by
          have := hwsplit0
          simp; omega
        by_cases hl : fs.length < b.source.length
        · simp [mergeSegs, hl, raise, bind, Except.bind] at h
        have hlen : (fs.take b.source.length).length = b.source.length := by simp; omega
        rcases hb : blockSing o sl p (fs.take b.source.length) b.sing with e | sing
        · simp [mergeSegs, hl, hb, bind, Except.bind] at h
        rcases hm : mergeSegs o sl cospans (p + segsWidth (fs.take b.source.length))
            (fs.drop b.source.length) gs with e | rest
        · by_cases hw0 : segsWidth (fs.take b.source.length) = 0
          · have hm' := hm
            simp only [hw0, Nat.add_zero] at hm'
            simp [mergeSegs, hl, hb, hm', hw0, bind, Except.bind, pure, Except.pure] at h
          · rcases hr : regsOf o sl p 0 ((cospans.drop p).take (segsWidth (fs.take b.source.length)))
                sing with e' | reg
            · simp [mergeSegs, hl, hb, hw0, hr, bind, Except.bind] at h
            · simp [mergeSegs, hl, hb, hm, hw0, hr, bind, Except.bind] at h
        refine ⟨_, rfl, ?_⟩
        by_cases hw0 : segsWidth (fs.take b.source.length) = 0
        · have hm' := hm
          simp only [hw0, Nat.add_zero] at hm'
          simp [mergeSegs, hl, hb, hm', hw0, bind, Except.bind, pure, Except.pure] at h
          exact ⟨_, hseg [] _ _ (by simp [hw0]), rest, hm, h.symm, hlen⟩
        · rcases hr : regsOf o sl p 0 ((cospans.drop p).take (segsWidth (fs.take b.source.length)))
              sing with e' | reg
          · simp [mergeSegs, hl, hb, hw0, hr, bind, Except.bind] at h
          · simp [mergeSegs, hl, hb, hm, hw0, hr, bind, Except.bind, pure, Except.pure] at h
            exact ⟨_, hseg _ _ _ hsrc, rest, hm, h.symm, hlen⟩
      have hsplit : fs = fs.take b.source.length ++ fs.drop b.source.length :=
        (List.take_append_drop _ _).symm
      have hwsplit := congrArg segsWidth hsplit
      rw [segsWidth_append] at hwsplit
      subst hw0
      have hw' : p + segsWidth (fs.take b.source.length) + segsWidth (fs.drop b.source.length)
          ≤ cospans.length := by omega
      obtain ⟨h1, h2⟩ := ih _ (t + 1) _ rest hw' hrest
      refine ⟨?_, by simp only [segsWidth, hseg, h2]; omega⟩
      have hlow : ∀ j ∈ segMap 0 (fs.take b.source.length),
          j < (List.replicate b.source.length t).length := by
        intro j hj; have := mem_segMap hj; simp; omega
      have hrep : (List.replicate b.source.length t).length = b.source.length := by simp
      have hs0 : segMap b.source.length (fs.drop b.source.length) =
          (segMap 0 (fs.drop b.source.length)).map (· + b.source.length) := by
        simpa using segMap_add 0 b.source.length (fs.drop b.source.length)
      conv_rhs => rw [hsplit, segMap_append, hlen, Nat.zero_add, hs0]
      have hcw : (Seg.cone b : Seg R).width = b.source.length := rfl
      simp only [segMap, hseg, h1, hcw, composeMap_append]
      rw [composeMap_low hlow,
        composeMap_const _ _ _ (fun j hj => by simpa using hlow j hj), length_segMap]
      congr 1
      have := composeMap_shift (segMap 0 (fs.drop b.source.length))
        (List.replicate b.source.length t) (segMap (t + 1) gs)
      rw [hrep] at this
      rw [this]

/-- **Sparse composition has the composite singular map** (on segments). -/
theorem compS_segMap (dom : DiagN D R) {f g h : List (Cone R)} {fs gs : List (Seg R)}
    (hc : compS o dom f g = .ok h) (hf : segsOf 0 dom.cospans.length f = some fs)
    (hg : segsOf 0 fs.length g = some gs) :
    ∃ m, segsOf 0 dom.cospans.length h = some m ∧
      segMap 0 m = composeMap (segMap 0 fs) (segMap 0 gs) := by
  simp only [compS] at hc
  obtain ⟨sl, -, hc⟩ := bind_ok.mp hc
  simp only [hf, hg, pure, Except.pure, bind, Except.bind] at hc
  rcases hm : mergeSegs o sl dom.cospans 0 fs gs with e | m
  · rw [hm] at hc; cases hc
  rw [hm] at hc
  simp only [Except.ok.injEq] at hc
  subst hc
  have hw := segsOf_width hf
  obtain ⟨h1, h2⟩ := mergeSegs_segMap o sl dom.cospans 0 0 fs gs m (by omega) hm
  refine ⟨m, ?_, h1⟩
  have := segsOf_conesOf (R := R) 0 m
  rwa [h2, hw] at this

/-- On dense bodies the singular map is `segMap`. -/
theorem bodiesMap_expandSegs (idR : R) :
    ∀ (t : Nat) (dom : List (Cospan R)) (s : List (Seg R)), segsWidth s ≤ dom.length →
      bodiesMap t (expandSegs idR dom s) = segMap t s ∧ (expandSegs idR dom s).length = s.length
  | _, _, [], _ => ⟨rfl, rfl⟩
  | t, c :: dom, .keep :: s, hw => by
    have := bodiesMap_expandSegs idR (t + 1) dom s (by simp [segsWidth, Seg.width] at hw ⊢; omega)
    simp [expandSegs, bodiesMap, segMap, idBody, Seg.width, this.1, this.2]
  | _, [], .keep :: s, hw => by simp [segsWidth, Seg.width] at hw
  | t, dom, .cone b :: s, hw => by
    have := bodiesMap_expandSegs idR (t + 1) (dom.drop b.source.length) s
      (by simp [segsWidth, Seg.width] at hw ⊢; omega)
    simp [expandSegs, bodiesMap, segMap, Seg.width, this.1, this.2]

/-- **Sparse composition agrees with dense composition** (singular maps).  If `f` and `g`
decode to dense bodies `bf` (over the domain cospans) and `bg` (over the cospans of the
middle diagram, which has one singular height per body of `bf`), the sparse composite
decodes, and its dense singular map is `bodiesMap bf` followed by `bodiesMap bg`, i.e.
`denseMap` of the composite is `denseMap bg ∘ denseMap bf`, the singular map of
`ZMap.comp`. -/
theorem compS_dense (dom : DiagN D R) (mid : List (Cospan R)) {f g h : List (Cone R)}
    {bf bg : List (ConeBody R)} (hc : compS o dom f g = .ok h)
    (hf : sparseToDense o.idR dom.cospans f = some bf)
    (hg : sparseToDense o.idR mid g = some bg) (hmid : mid.length = bf.length) :
    ∃ bh, sparseToDense o.idR dom.cospans h = some bh ∧
      bodiesMap 0 bh = composeMap (bodiesMap 0 bf) (bodiesMap 0 bg) := by
  simp only [sparseToDense] at hf hg ⊢
  obtain ⟨fs, hfs, rfl⟩ := Option.map_eq_some_iff.mp hf
  obtain ⟨gs, hgs, rfl⟩ := Option.map_eq_some_iff.mp hg
  have hwf := segsOf_width hfs
  have hwg := segsOf_width hgs
  have ef := bodiesMap_expandSegs o.idR 0 dom.cospans fs (by omega)
  have eg := bodiesMap_expandSegs o.idR 0 mid gs (by omega)
  rw [hmid, ef.2] at hgs
  obtain ⟨m, hm, hmap⟩ := compS_segMap o dom hc hfs hgs
  have hwm := segsOf_width hm
  refine ⟨_, by rw [hm]; rfl, ?_⟩
  rw [(bodiesMap_expandSegs o.idR 0 dom.cospans m (by omega)).1, ef.1, eg.1, hmap]

end Comp

end Diagram.Internal
