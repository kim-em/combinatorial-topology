module

public import Diagram.Typing.RewMap

/-!
# Diagram.Typing.DecLift — decoding commutes with an operation, one level up

An operation `φ` on codes that commutes with the walks (`fwd`, `bwd`) and whose decoding is an
operation `F` on the label level, on checked codes satisfying a side condition `PO`, lifts one
level up: `φ` applied to the source of a code of the next level decodes to `F` lifted slice by
slice (`LiftHyp.succ`). The side condition lifts to "every slice satisfies it, every leg
satisfies `PM`", and for checked codes it is read off the first slice (`LiftHyp.walk`).
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Theory.Shape Diagram.Core Diagram.Theory.Normalize.Relative Diagram.Internal

section Checked

variable {D R : Type} [Inhabited D] {o : LevelOps D R}

theorem checkD_slices (hf : FwdSound o) {d : DiagN D R} (hd : (succOps o).checkD d = .ok ()) :
    ∃ sl, slicesAux o d.source d.cospans = .ok sl ∧ SliceOK o sl d.cospans := by
  change (do o.checkD d.source; walkCheck o 0 d.source d.cospans) = Except.ok () at hd
  obtain ⟨u, hu, hw⟩ := bind_ok.mp hd
  cases u
  exact (walk_ok_iff hf 0 d.source d.cospans).mp ⟨hu, hw⟩

omit [Inhabited D] in
theorem checkR_cod {d d' : DiagN D R} {cones : List (Cone R)}
    (hc : (succOps o).checkR cones d = .ok d') :
    spliceFwd o 0 cones d.cospans = .ok d'.cospans ∧ d' = ⟨d.source, d'.cospans⟩ := by
  change (do
    let sl ← slicesAux o d.source d.cospans
    let cs ← spliceFwd o 0 cones d.cospans
    checkCones o sl 0 cones
    pure { d with cospans := cs }) = Except.ok d' at hc
  obtain ⟨_, _, hc⟩ := bind_ok.mp hc
  obtain ⟨cs, hcs, hc⟩ := bind_ok.mp hc
  obtain ⟨_, _, hc⟩ := bind_ok.mp hc
  simp only [pure, Except.pure, Except.ok.injEq] at hc
  subst hc
  exact ⟨hcs, rfl⟩

/-- **The witnesses of a checked rewrite** are as many as the heights of its domain, and each
is checked out of its singular slice. -/
theorem checkR_wit (hf : FwdSound o) (hcod : CodOK o)
    (hid : ∀ a, o.checkD a = .ok () → o.checkR o.idR a = .ok a) {d d' : DiagN D R}
    {cones : List (Cone R)} (hd : (succOps o).checkD d = .ok ())
    (hc : (succOps o).checkR cones d = .ok d') {sl : List D}
    (hsl : slicesAux o d.source d.cospans = .ok sl) {bs : List (ConeBody R)}
    (hbs : sparseToDense o.idR d.cospans cones = some bs) :
    (bs.flatMap ConeBody.sing).length = d.cospans.length ∧
    ∀ j, j < d.cospans.length → ∃ y,
      o.checkR ((bs.flatMap ConeBody.sing).getD j o.idR) (sl.getD (2 * j + 1) default) = .ok y := by
  obtain ⟨sl', fs, hsl', hfs, hF, -⟩ := checkR_segsOK hc
  rw [hsl] at hsl'; obtain rfl := Except.ok.inj hsl'
  obtain ⟨sl₄, hsl₄, hok⟩ := checkD_slices hf hd
  rw [hsl] at hsl₄; obtain rfl := Except.ok.inj hsl₄
  have hwf := segsOf_width hfs
  have hbs' : expandSegs o.idR d.cospans fs = bs := by
    simp only [sparseToDense, hfs, Option.map_some, Option.some.injEq] at hbs; exact hbs
  subst hbs'
  have hsings := segsOK_sings hF
  have hat := segsOK_at hF
  simp only [Nat.zero_add] at hat
  rw [flatMap_sing_expandSegs o.idR d.cospans fs (by omega)]
  refine ⟨by rw [length_flatSing o.idR fs hsings]; omega, fun j hj => ?_⟩
  obtain ⟨i, u, hi, hu, rfl⟩ := seg_block fs j (by omega)
  rw [List.getD_eq_getElem?_getD, flatSing_at o.idR fs hsings i u hi hu]
  cases hs : fs[i] with
  | keep =>
    have hu0 : u = 0 := by simp [hs, Seg.width] at hu; omega
    subst hu0
    exact ⟨_, hid _ (sliceOK_sing hcod hok hj)⟩
  | cone b =>
    obtain ⟨hcc, -, -, -⟩ := (hat i hi).2 b hs
    obtain ⟨-, ts, ht1, -⟩ := checkCone_iff.mp hcc
    obtain ⟨-, -, l1, -, hS, -⟩ := checkCone_facts hcc ht1
    rw [hs] at hu
    have hu' : u < b.sing.length := by rw [l1]; exact hu
    refine ⟨ts, ?_⟩
    simp only [Seg.sings, List.getElem?_eq_getElem hu', Option.getD_some]
    exact hS u _ (List.getElem?_eq_getElem hu')

end Checked

/-! ## Slices of an operated code -/

section Map

variable {D R : Type} {o : LevelOps D R} {φ : D → D} {ρ : R → R}

theorem slicesAux_map (hf : ∀ r x y, o.fwd r x = .ok y → o.fwd (ρ r) (φ x) = .ok (φ y))
    (hb : ∀ r x y, o.bwd r x = .ok y → o.bwd (ρ r) (φ x) = .ok (φ y)) :
    ∀ (cs : List (Cospan R)) (r : D) (sl : List D), slicesAux o r cs = .ok sl →
      slicesAux o (φ r) (cs.map (cmap ρ)) = .ok (sl.map φ)
  | [], r, sl, h => by
    simp only [slicesAux, Except.ok.injEq] at h ⊢; subst h; rfl
  | c :: cs, r, sl, h => by
    simp only [slicesAux] at h
    simp only [List.map_cons, slicesAux]
    obtain ⟨s, hs, h⟩ := bind_ok.mp h
    obtain ⟨r', hr', h⟩ := bind_ok.mp h
    obtain ⟨tl, htl, h⟩ := bind_ok.mp h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    rw [show (cmap ρ c).fwd = ρ c.fwd from rfl, hf _ _ _ hs]
    simp only [bind, Except.bind]
    rw [show (cmap ρ c).bwd = ρ c.bwd from rfl, hb _ _ _ hr']
    simp only
    rw [slicesAux_map hf hb cs r' tl htl]
    rfl

theorem getD_map_lt {α : Type} [Inhabited α] (f : α → α) (l : List α) (k : Nat)
    (h : k < l.length) : (l.map f).getD k default = f (l.getD k default) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

end Map

/-! ## The hypotheses, and their lift -/

section Lift

variable {D R : Type} [Inhabited D] {o : LevelOps D R} {L : Level}
  {dO : D → Option L.Obj} {dM : D → R → Option L.Mor}

variable (o L dO dM) in
/-- What one level of an operation satisfies: it commutes with the walks, decodes to `F` on
checked codes under the side condition `PO`, the side condition is invariant along checked
rewrites, and decoded rewrites out of codes satisfying it satisfy `PM`. -/
structure LiftHyp (φ : D → D) (ρ : R → R) (F : LOp L) (PO : L.Obj → Prop) (PM : L.Mor → Prop) :
    Prop where
  fwd : ∀ r x y, o.fwd r x = .ok y → o.fwd (ρ r) (φ x) = .ok (φ y)
  bwd : ∀ r x y, o.bwd r x = .ok y → o.bwd (ρ r) (φ x) = .ok (φ y)
  idR : ρ o.idR = o.idR
  obj : ∀ x X, o.checkD x = .ok () → dO x = some X → PO X → dO (φ x) = some (F.o X)
  mor : ∀ x r y f, o.checkD x = .ok () → o.checkR r x = .ok y → dM x r = some f →
    PO (L.src f) → dM (φ x) (ρ r) = some (F.m f)
  glob : ∀ x r y f, o.checkD x = .ok () → o.checkR r x = .ok y → dM x r = some f →
    (PO (L.src f) ↔ PO (L.tgt f))
  pm : ∀ x r y f, o.checkD x = .ok () → o.checkR r x = .ok y → dM x r = some f →
    PO (L.src f) → PM f
  id : ∀ A, F.m (L.id A) = L.id (F.o A)

omit [Inhabited D] in
theorem LiftHyp.congr {φ φ' : D → D} {ρ ρ' : R → R} {F : LOp L} {PO : L.Obj → Prop}
    {PM : L.Mor → Prop} (H : LiftHyp o L dO dM φ ρ F PO PM) (hφ : ∀ x, φ x = φ' x)
    (hρ : ∀ r, ρ r = ρ' r) : LiftHyp o L dO dM φ' ρ' F PO PM := by
  obtain rfl : φ = φ' := funext hφ
  obtain rfl : ρ = ρ' := funext hρ
  exact H

/-- The side condition one level up, on zigzags. -/
def POz (PO : L.Obj → Prop) (PM : L.Mor → Prop) (X : Zigzag L) : Prop :=
  (∀ i, PO (X.reg i)) ∧ (∀ j, PO (X.sing j)) ∧ (∀ j, PM (X.fwd j)) ∧ (∀ j, PM (X.bwd j))

/-- The side condition one level up, on zigzag maps. -/
def PMz (PO : L.Obj → Prop) (PM : L.Mor → Prop) (f : ZMap L) : Prop :=
  POz PO PM f.dom ∧ POz PO PM f.cod ∧ (∀ j, PM (f.singC j)) ∧
    ∀ i, f.regC i = L.id (f.dom.reg (f.reg i))

/-- The operation one level up: applied to the source, and to the legs. -/
def phiZ (φ : D → D) (ρ : R → R) (d : DiagN D R) : DiagN D R :=
  ⟨φ d.source, d.cospans.map (cmap ρ)⟩

variable {φ : D → D} {ρ : R → R} {F : LOp L} {PO : L.Obj → Prop} {PM : L.Mor → Prop}

/-- The legs of a checked code decode to rewrites between its decoded slices. -/
theorem decZ_legs (hS : Sound o L dO dM) (hf : FwdSound o) {d : DiagN D R}
    (hd : (succOps o).checkD d = .ok ()) {X : Zigzag L} (hX : decZ o L dO dM d = some X) :
    ∃ sl, slicesAux o d.source d.cospans = .ok sl ∧ SliceOK o sl d.cospans ∧
      ∃ hk : X.len = d.cospans.length,
      (∀ i : Fin (X.len + 1), dO (sl.getD (2 * i.val) default) = some (X.reg i)) ∧
      (∀ j : Fin X.len, dO (sl.getD (2 * j.val + 1) default) = some (X.sing j)) ∧
      (∀ j : Fin X.len, dM (sl.getD (2 * j.val) default)
        (d.cospans[j.val]'(hk ▸ j.isLt)).fwd = some (X.fwd j)) ∧
      (∀ j : Fin X.len, dM (sl.getD (2 * (j.val + 1)) default)
        (d.cospans[j.val]'(hk ▸ j.isLt)).bwd = some (X.bwd j)) ∧
      (∀ j : Fin X.len, L.src (X.fwd j) = X.reg j.castSucc ∧ L.tgt (X.fwd j) = X.sing j) ∧
      (∀ j : Fin X.len, L.src (X.bwd j) = X.reg j.succ ∧ L.tgt (X.bwd j) = X.sing j) := by
  obtain ⟨sl, hsl, hok⟩ := checkD_slices hf hd
  obtain ⟨sl', hsl', hk, hreg, hsing, hfwd, hbwd⟩ := decZ_some hX
  rw [hsl] at hsl'; obtain rfl := Except.ok.inj hsl'
  refine ⟨sl, hsl, hok, hk, hreg, hsing, hfwd, hbwd, fun j => ?_, fun j => ?_⟩
  · obtain ⟨g, hg, -, hs, ht⟩ := hS.mor _ _ _ (hok.reg_ok j.val (by omega))
      (hok.fwd_ok j.val (by omega))
    have e := some_inj_eq hg (hfwd j)
    subst e
    exact ⟨some_inj_eq hs (hreg j.castSucc), some_inj_eq ht (hsing j)⟩
  · obtain ⟨g, hg, -, hs, ht⟩ := hS.mor _ _ _ (hok.reg_ok (j.val + 1) (by omega))
      (hok.bwd_ok j.val (by omega))
    have e := some_inj_eq hg (hbwd j)
    subst e
    exact ⟨some_inj_eq hs (hreg j.succ), some_inj_eq ht (hsing j)⟩

/-- **The side condition of a checked code is read off its first slice.** -/
theorem LiftHyp.walk (H : LiftHyp o L dO dM φ ρ F PO PM) (hS : Sound o L dO dM) (hf : FwdSound o)
    {d : DiagN D R} (hd : (succOps o).checkD d = .ok ()) {X : Zigzag L}
    (hX : decZ o L dO dM d = some X) : POz PO PM X ↔ PO (X.reg 0) := by
  obtain ⟨sl, -, hok, hk, hreg, hsing, hfwd, hbwd, hF, hB⟩ := decZ_legs hS hf hd hX
  have key : ∀ j : Fin X.len, (PO (X.reg j.castSucc) ↔ PO (X.sing j)) ∧
      (PO (X.reg j.succ) ↔ PO (X.sing j)) := by
    intro j
    have g1 := H.glob _ _ _ _ (hok.reg_ok j.val (by omega)) (hok.fwd_ok j.val (by omega))
      (hfwd j)
    have g2 := H.glob _ _ _ _ (hok.reg_ok (j.val + 1) (by omega)) (hok.bwd_ok j.val (by omega))
      (hbwd j)
    rw [(hF j).1, (hF j).2] at g1
    rw [(hB j).1, (hB j).2] at g2
    exact ⟨g1, g2⟩
  have hr : ∀ i (h : i < X.len + 1), PO (X.reg ⟨i, h⟩) ↔ PO (X.reg 0) := by
    intro i
    induction i with
    | zero => intro h; rfl
    | succ i ih =>
      intro h
      have := key ⟨i, by omega⟩
      rw [← ih (by omega)]
      exact this.2.trans this.1.symm
  constructor
  · exact fun h => h.1 0
  · intro h0
    have hR : ∀ i, PO (X.reg i) := fun i => (hr i.val i.isLt).mpr h0
    refine ⟨hR, fun j => (key j).1.mp (hR _), fun j => ?_, fun j => ?_⟩
    · refine H.pm _ _ _ _ (hok.reg_ok j.val (by omega)) (hok.fwd_ok j.val (by omega)) (hfwd j) ?_
      rw [(hF j).1]; exact hR _
    · refine H.pm _ _ _ _ (hok.reg_ok (j.val + 1) (by omega)) (hok.bwd_ok j.val (by omega))
        (hbwd j) ?_
      rw [(hB j).1]; exact hR _

/-- **Objects, one level up.** -/
theorem LiftHyp.objZ (H : LiftHyp o L dO dM φ ρ F PO PM) (hS : Sound o L dO dM) (hf : FwdSound o)
    (hcod : CodOK o) {d : DiagN D R} (hd : (succOps o).checkD d = .ok ()) {X : Zigzag L}
    (hX : decZ o L dO dM d = some X) (hP : POz PO PM X) :
    decZ o L dO dM (phiZ φ ρ d) = some (liftZ F X) := by
  obtain ⟨sl, hsl, hok, hk, hreg, hsing, hfwd, hbwd, hF, hB⟩ := decZ_legs hS hf hd hX
  have hl := (slicesAux_spec hsl).1
  have hsl' := slicesAux_map H.fwd H.bwd d.cospans d.source sl hsl
  have hb : ∀ k, k ≤ 2 * X.len → k < sl.length := by intro k hk'; omega
  refine decZ_eq o (d := phiZ φ ρ d) hsl' (liftZ F X) (by simp [phiZ, liftZ, hk]) (fun i => ?_)
    (fun j => ?_) (fun j => ?_) (fun j => ?_)
  · obtain ⟨i, hi⟩ := i
    change i < X.len + 1 at hi
    dsimp only
    rw [getD_map_lt _ _ _ (hb _ (by omega))]
    exact H.obj _ _ (hok.reg_ok i (by omega)) (hreg ⟨i, hi⟩) (hP.1 ⟨i, hi⟩)
  · obtain ⟨j, hj⟩ := j
    change j < X.len at hj
    dsimp only
    rw [getD_map_lt _ _ _ (hb _ (by omega))]
    exact H.obj _ _ (sliceOK_sing hcod hok (by omega)) (hsing ⟨j, hj⟩) (hP.2.1 ⟨j, hj⟩)
  · obtain ⟨j, hj⟩ := j
    change j < X.len at hj
    dsimp only
    rw [getD_map_lt _ _ _ (hb _ (by omega))]
    simp only [phiZ, List.getElem_map]
    refine H.mor _ _ _ _ (hok.reg_ok j (by omega)) (hok.fwd_ok j (by omega)) (hfwd ⟨j, hj⟩) ?_
    erw [(hF ⟨j, hj⟩).1]; exact hP.1 _
  · obtain ⟨j, hj⟩ := j
    change j < X.len at hj
    dsimp only
    rw [getD_map_lt _ _ _ (hb _ (by omega))]
    simp only [phiZ, List.getElem_map]
    refine H.mor _ _ _ _ (hok.reg_ok (j + 1) (by omega)) (hok.bwd_ok j (by omega))
      (hbwd ⟨j, hj⟩) ?_
    erw [(hB ⟨j, hj⟩).1]; exact hP.1 _


theorem codZ (hf : FwdSound o) (hb : BwdComplete o) {d d' : DiagN D R} {cones : List (Cone R)}
    (hd : (succOps o).checkD d = .ok ()) (hc : (succOps o).checkR cones d = .ok d') {cs' : List (Cospan R)}
    (hcs : spliceFwd o 0 cones d.cospans = .ok cs') :
    (succOps o).checkD ⟨d.source, cs'⟩ = .ok () := by
  obtain ⟨hcs', hd'e⟩ := checkR_cod hc
  rw [hcs] at hcs'
  rw [Except.ok.inj hcs', ← hd'e]
  exact codOK_succOps hf hb _ _ _ hd hc

/-- The side condition is invariant along checked rewrites, one level up. -/
theorem LiftHyp.globZ (H : LiftHyp o L dO dM φ ρ F PO PM) (hS : Sound o L dO dM) (hf : FwdSound o)
    (hb : BwdComplete o) {d d' : DiagN D R} {cones : List (Cone R)}
    (hd : (succOps o).checkD d = .ok ()) (hc : (succOps o).checkR cones d = .ok d') {f : ZMap L}
    (hfz : decZM o L dO dM d cones = some f) : POz PO PM f.dom ↔ POz PO PM f.cod := by
  obtain ⟨sl, cs', bs, hsl, hcs, -, hX, hY, -⟩ := decZM_some hfz
  have hd' := codZ hf hb hd hc hcs
  rw [H.walk hS hf hd hX, H.walk hS hf hd' hY]
  obtain ⟨sl1, h1, -, r1, -⟩ := decZ_some hX
  obtain ⟨sl2, h2, -, r2, -⟩ := decZ_some hY
  have a := r1 0
  have b := r2 0
  simp only [Fin.val_zero, Nat.mul_zero] at a b
  rw [slicesAux_head h1] at a
  rw [slicesAux_head h2] at b
  rw [some_inj_eq a b]

/-- The witnesses of a decoded checked rewrite, operated on. -/
theorem LiftHyp.wit (H : LiftHyp o L dO dM φ ρ F PO PM) (hS : Sound o L dO dM) (hf : FwdSound o)
    (hcod : CodOK o) {d d' : DiagN D R} {cones : List (Cone R)}
    (hd : (succOps o).checkD d = .ok ()) (hc : (succOps o).checkR cones d = .ok d') {f : ZMap L}
    (hfz : decZM o L dO dM d cones = some f) (hP : POz PO PM f.dom) :
    ∃ sl bs, slicesAux o d.source d.cospans = .ok sl ∧
      sparseToDense o.idR d.cospans cones = some bs ∧ ∀ j : Fin f.dom.len,
      dM ((sl.map φ).getD (2 * j.val + 1) default) (ρ ((bs.flatMap ConeBody.sing).getD j.val o.idR)) =
        some (F.m (f.singC j)) ∧ PM (f.singC j) := by
  obtain ⟨sl, cs', bs, hsl, hcs, hbs, hX, hY, -, -, hsingC, -⟩ := decZM_some hfz
  obtain ⟨-, hwit⟩ := checkR_wit hf hcod hS.idOK hd hc hsl hbs
  obtain ⟨sl₀, hsl₀, hok, hk, -, hsing, -⟩ := decZ_legs hS hf hd hX
  rw [hsl] at hsl₀; obtain rfl := Except.ok.inj hsl₀
  have hl := (slicesAux_spec hsl).1
  refine ⟨sl, bs, hsl, hbs, fun ⟨j, hj⟩ => ?_⟩
  dsimp only
  rw [getD_map_lt _ _ _ (by omega)]
  obtain ⟨y, hy⟩ := hwit j (by omega)
  have hck := sliceOK_sing hcod hok (q := j) (by omega)
  obtain ⟨g, hg, -, hgs, -⟩ := hS.mor _ _ _ hck hy
  have eg := some_inj_eq hg (hsingC ⟨j, hj⟩)
  have hps : PO (L.src (f.singC ⟨j, hj⟩)) := by
    rw [← eg, some_inj_eq hgs (hsing ⟨j, hj⟩)]; exact hP.2.1 _
  exact ⟨H.mor _ _ _ _ hck hy (hsingC ⟨j, hj⟩) hps, H.pm _ _ _ _ hck hy (hsingC ⟨j, hj⟩) hps⟩

/-- **Rewrites, one level up.** -/
theorem LiftHyp.morZ (H : LiftHyp o L dO dM φ ρ F PO PM) (hS : Sound o L dO dM) (hf : FwdSound o)
    (hb : BwdComplete o) (hcod : CodOK o) {d d' : DiagN D R} {cones : List (Cone R)}
    (hd : (succOps o).checkD d = .ok ()) (hc : (succOps o).checkR cones d = .ok d') {f : ZMap L}
    (hfz : decZM o L dO dM d cones = some f) (hP : POz PO PM f.dom) :
    decZM o L dO dM (phiZ φ ρ d) (liftR ρ cones) = some (liftZM F f) := by
  have hPc := (H.globZ hS hf hb hd hc hfz).mp hP
  obtain ⟨sl, cs', bs, hsl, hcs, hbs, hX, hY, -, -, hsingC, -⟩ := decZM_some hfz
  obtain ⟨sl₁, bs₁, hsl₁, hbs₁, hsC⟩ := H.wit hS hf hcod hd hc hfz hP
  rw [hsl] at hsl₁; obtain rfl := Except.ok.inj hsl₁
  rw [hbs] at hbs₁; obtain rfl := Option.some.inj hbs₁
  have hd' := codZ hf hb hd hc hcs
  have hX' := H.objZ hS hf hcod hd hX hP
  have hY' := H.objZ hS hf hcod hd' hY hPc
  have hlen : (bs.flatMap ConeBody.source).length = f.dom.len ∧ bs.length = f.cod.len := by
    unfold decZM at hfz
    rw [hX, hcs, hsl, hbs] at hfz
    dsimp only at hfz
    rw [hY] at hfz
    dsimp only at hfz
    split at hfz
    · assumption
    · cases hfz
  have hfeq : ZMap.mk f.dom f.cod
      (fun j => Fin.cast hlen.2 (denseMap bs (Fin.cast hlen.1.symm j)))
      (regDual (fun j => Fin.cast hlen.2 (denseMap bs (Fin.cast hlen.1.symm j))))
      f.singC (fun i => L.id (f.dom.reg (regDual
        (fun j => Fin.cast hlen.2 (denseMap bs (Fin.cast hlen.1.symm j))) i))) = f := by
    unfold decZM at hfz
    rw [hX, hcs, hsl, hbs] at hfz
    dsimp only at hfz
    rw [hY] at hfz
    dsimp only at hfz
    rw [dite_eq_left_of_eq_true (eq_true hlen)] at hfz
    simp only [optFn_eq_some.mpr hsingC, bind, Option.bind, pure, Option.some.injEq] at hfz
    exact hfz
  have hsl2 : slicesAux o (phiZ φ ρ d).source (phiZ φ ρ d).cospans = .ok (sl.map φ) :=
    slicesAux_map H.fwd H.bwd d.cospans d.source sl hsl
  have hcs2 : spliceFwd o 0 (liftR ρ cones) (phiZ φ ρ d).cospans = .ok (cs'.map (cmap ρ)) :=
    spliceFwd_map o ρ cones 0 _ _ hcs
  have hbs2 : sparseToDense o.idR (phiZ φ ρ d).cospans (liftR ρ cones) = some (bs.map (bmap ρ)) :=
    sparseToDense_map ρ o.idR H.idR hbs
  have hY2 : decZ o L dO dM ⟨(phiZ φ ρ d).source, cs'.map (cmap ρ)⟩ = some (liftZ F f.cod) := hY'
  have hlen' : ((bs.map (bmap ρ)).flatMap ConeBody.source).length = (liftZ F f.dom).len ∧
      (bs.map (bmap ρ)).length = (liftZ F f.cod).len := by
    rw [flatMap_source_map, List.length_map]; exact hlen
  unfold decZM
  rw [hX', hcs2, hsl2, hbs2]
  dsimp only
  rw [hY2]
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true hlen')]
  have hsC' : optFn (fun j : Fin (liftZ F f.dom).len => dM ((sl.map φ).getD (2 * j.val + 1) default)
      (((bs.map (bmap ρ)).flatMap ConeBody.sing).getD j.val o.idR)) =
      some (fun j => F.m (f.singC j)) := by
    refine optFn_eq_some.mpr (fun j => ?_)
    rw [flatMap_sing_map, getD_map_def ρ _ _ _ H.idR]
    exact (hsC j).1
  rw [hsC']
  simp only [bind, Option.bind, pure, denseMap_map, Fin.cast_cast]
  conv_rhs => rw [← hfeq]
  simp only [liftZM, H.id]
  rfl

theorem LiftHyp.pmZ (H : LiftHyp o L dO dM φ ρ F PO PM) (hS : Sound o L dO dM) (hf : FwdSound o)
    (hb : BwdComplete o) (hcod : CodOK o) {d d' : DiagN D R} {cones : List (Cone R)}
    (hd : (succOps o).checkD d = .ok ()) (hc : (succOps o).checkR cones d = .ok d') {f : ZMap L}
    (hfz : decZM o L dO dM d cones = some f) (hP : POz PO PM f.dom) : PMz PO PM f := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hregC⟩ := decZM_some hfz
  obtain ⟨_, _, _, _, hsC⟩ := H.wit hS hf hcod hd hc hfz hP
  exact ⟨hP, (H.globZ hS hf hb hd hc hfz).mp hP, fun j => (hsC j).2, hregC⟩

/-- **The hypotheses lift one level up.** -/
theorem LiftHyp.succ (H : LiftHyp o L dO dM φ ρ F PO PM) (hS : Sound o L dO dM) (hf : FwdSound o)
    (hb : BwdComplete o) (hcod : CodOK o) :
    LiftHyp (succOps o) L.zz (decZ o L dO dM) (decZM o L dO dM) (phiZ φ ρ) (liftR ρ) F.zz
      (POz PO PM) (PMz PO PM) where
  fwd r x y h := by
    simp only [succOps] at h ⊢
    obtain ⟨cs, hcs, h⟩ := bind_ok.mp h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    simp only [phiZ, spliceFwd_map o ρ r 0 _ _ hcs]; rfl
  bwd r x y h := by
    simp only [succOps] at h ⊢
    obtain ⟨cs, hcs, h⟩ := bind_ok.mp h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    simp only [phiZ, spliceBwd_map o ρ r 0 _ _ hcs]; rfl
  idR := rfl
  obj x X hx hX hP := H.objZ hS hf hcod hx hX hP
  mor x r y f hx hr hfz hP := H.morZ hS hf hb hcod hx hr hfz hP
  glob x r y f hx hr hfz := H.globZ hS hf hb hx hr hfz
  pm x r y f hx hr hfz hP := H.pmZ hS hf hb hcod hx hr hfz hP
  id X := by
    show liftZM F (ZMap.id X) = ZMap.id (liftZ F X)
    simp only [liftZM, ZMap.id, H.id]
    rfl

end Lift

end Diagram.Typing
