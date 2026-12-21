module

public import Diagram.Theory.Normalize.LBundle
public import Diagram.Theory.Normalize.Tower

/-!
# Diagram.Theory.Normalize.Total — the total poset as the next base, and reclassification

Brief N-towerN, step 1c.  A height-`n` tower is a chain of bundles, each over the
total poset of the one below.  This file supplies the two pieces of the recursion
step "normalise the top bundle over its base, reclassify it as labels on the lower
tower".

* **Presented bases.**  `Graph`: finitely many elements and generating arrows.
  `GBundle G`: a bundle over `G` in singular-function form (`GBundle.toO` is its
  `OBundle`).
* **The total poset as the next base** (`GBundle.total E φ`).
  - Elements: the pairs `(b, p)` with `p` a position of the fibre over `b`.
  - Arrows: the fibre legs `r_j → s_j ← r_{j+1}` of every fibre (`GBundle.leg`),
    and one cross incidence `(src a, x) → (tgt a, φ a x)` per base arrow `a` and
    source position `x` (`GBundle.cross`).  These are the incidences that carry the
    cross labels of `LBundle`.  The targets `φ` are data (`CrossTgt`).
  - Elements and arrows are numbered by explicit offsets (`sig`, `sigEnc`,
    `sigDec`), so everything reduces in the kernel.
  - `total_src_leg`, `total_tgt_leg`, `total_src_cross`, `total_tgt_cross` give
    the incidences.
* **The classifying level with cross labels** `BX M`.
  - Objects: `M`-labelled intervals.
  - Morphisms: source, target, singular function and the list of cross labels at
    the source positions.
  - The identity of `x` has the identity singular function and the identity of
    `M` at every position.
* **Reclassification** (`reclassX`, `reclassCr`): a coarsening `c` of a bundle with
  cross labels over `E.total φ` becomes a labelling of `E` in `BX M`.
  - An element of the total poset is labelled by its coarse fibre.
  - A fibre leg and a cross incidence are labelled by the coarse singular function
    and the coarse cross labels over it (`morLab`).
  - `reclassX_triv_iff` and `morLab_eq_id_iff` characterise trivially labelled
    singulars of the reclassified bundle; `pin_reclass_eq_false_iff` its pins.
-/

@[expose] public section

namespace Diagram.Theory.Normalize

open Diagram.Theory.Shape LInt

/-! ## Finite sums of finite types, by offsets -/

/-- `∑ b, m b`, by recursion. -/
def sig : (n : ℕ) → (Fin n → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, m => m ⟨0, Nat.succ_pos n⟩ + sig n fun b => m b.succ

/-- The offset encoding `(b, i) ↦ m 0 + ⋯ + m (b-1) + i`. -/
def sigEnc : (n : ℕ) → (m : Fin n → ℕ) → (b : Fin n) → Fin (m b) → Fin (sig n m)
  | _ + 1, _, ⟨0, _⟩, i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩
  | n + 1, m, ⟨b + 1, hb⟩, i =>
    ⟨m ⟨0, Nat.succ_pos n⟩ + (sigEnc n (fun b => m b.succ) ⟨b, Nat.lt_of_succ_lt_succ hb⟩ i).val,
      Nat.add_lt_add_left (sigEnc n (fun b => m b.succ) ⟨b, Nat.lt_of_succ_lt_succ hb⟩ i).isLt _⟩

/-- Decoding. -/
def sigDec : (n : ℕ) → (m : Fin n → ℕ) → Fin (sig n m) → Σ b : Fin n, Fin (m b)
  | 0, _, i => Fin.elim0 i
  | n + 1, m, i =>
    if h : i.val < m ⟨0, Nat.succ_pos n⟩ then ⟨⟨0, Nat.succ_pos n⟩, ⟨i.val, h⟩⟩
    else
      let r := sigDec n (fun b => m b.succ) ⟨i.val - m ⟨0, Nat.succ_pos n⟩, by
        have := i.isLt; simp only [sig] at this; omega⟩
      ⟨r.1.succ, r.2⟩

theorem sigDec_sigEnc : ∀ (n : ℕ) (m : Fin n → ℕ) (b : Fin n) (i : Fin (m b)),
    sigDec n m (sigEnc n m b i) = ⟨b, i⟩
  | n + 1, m, ⟨0, h0⟩, i => by
    have hlt : (sigEnc (n + 1) m ⟨0, h0⟩ i).val < m ⟨0, Nat.succ_pos n⟩ := i.isLt
    rw [sigDec, dite_eq_left_of_eq_true (eq_true hlt)]
    rfl
  | n + 1, m, ⟨b + 1, hb⟩, i => by
    have hval : (sigEnc (n + 1) m ⟨b + 1, hb⟩ i).val = m ⟨0, Nat.succ_pos n⟩ +
        (sigEnc n (fun b => m b.succ) ⟨b, Nat.lt_of_succ_lt_succ hb⟩ i).val := rfl
    have hge : ¬ (sigEnc (n + 1) m ⟨b + 1, hb⟩ i).val < m ⟨0, Nat.succ_pos n⟩ := by
      rw [hval]; omega
    rw [sigDec, dite_eq_right_of_eq_false (eq_false hge)]
    have e : (⟨(sigEnc (n + 1) m ⟨b + 1, hb⟩ i).val - m ⟨0, Nat.succ_pos n⟩, by
        have := (sigEnc (n + 1) m ⟨b + 1, hb⟩ i).isLt; simp only [sig] at this; omega⟩ :
          Fin (sig n fun b => m b.succ)) =
        sigEnc n (fun b => m b.succ) ⟨b, Nat.lt_of_succ_lt_succ hb⟩ i :=
      Fin.ext (by show _ - _ = _; omega)
    have h2 := congrArg (sigDec n (fun b => m b.succ)) e
    rw [sigDec_sigEnc n (fun b => m b.succ) ⟨b, Nat.lt_of_succ_lt_succ hb⟩ i] at h2
    exact congrArg (fun r : Σ b : Fin n, Fin (m b.succ) => (⟨r.1.succ, r.2⟩ : Σ b, Fin (m b))) h2

theorem sigDec_eq_of_val {n : ℕ} {m : Fin n → ℕ} {x : Fin (sig n m)} {b : Fin n} {i : Fin (m b)}
    (h : x.val = (sigEnc n m b i).val) : sigDec n m x = ⟨b, i⟩ := by
  rw [show x = sigEnc n m b i from Fin.ext h, sigDec_sigEnc]

theorem sigEnc_injective {n : ℕ} {m : Fin n → ℕ} {b b' : Fin n} {i : Fin (m b)} {i' : Fin (m b')}
    (h : sigEnc n m b i = sigEnc n m b' i') : (⟨b, i⟩ : Σ b, Fin (m b)) = ⟨b', i'⟩ := by
  rw [← sigDec_sigEnc n m b i, ← sigDec_sigEnc n m b' i', h]

/-! ## Presented bases and bundles over them -/

/-- A finite presented base: elements and generating arrows. -/
structure Graph where
  n : ℕ
  na : ℕ
  src : Fin na → Fin n
  tgt : Fin na → Fin n

/-- The point. -/
abbrev Graph.point : Graph := ⟨1, 0, Fin.elim0, Fin.elim0⟩

/-- A bundle over a presented base, in singular-function form. -/
structure GBundle (G : Graph) where
  len : Fin G.n → ℕ
  sing : ∀ a, Fin (len (G.src a)) → Fin (len (G.tgt a))

namespace GBundle

variable {G : Graph} (E : GBundle G)

/-- The underlying `OBundle`. -/
abbrev toO : OBundle := ⟨G.n, E.len, G.na, G.src, G.tgt, E.sing⟩

/-- Targets of the cross incidences: `(src a, x) → (tgt a, φ a x)`. -/
abbrev CrossTgt : Type := ∀ a : Fin G.na, Pos (E.len (G.src a)) → Pos (E.len (G.tgt a))

/-- Number of fibre legs. -/
def nLeg : ℕ := sig G.n fun b => 2 * E.len b

/-- Number of cross incidences. -/
def nCross : ℕ := sig G.na fun a => 2 * E.len (G.src a) + 1

variable (φ : E.CrossTgt)

/-- Source of a fibre leg, as an element of the total poset. -/
def legSrc (d : Σ b, Fin (2 * E.len b)) : Fin (sig G.n fun b => 2 * E.len b + 1) :=
  sigEnc G.n (fun b => 2 * E.len b + 1) d.1 (arrSrc d.2)

/-- Target of a fibre leg. -/
def legTgt (d : Σ b, Fin (2 * E.len b)) : Fin (sig G.n fun b => 2 * E.len b + 1) :=
  sigEnc G.n (fun b => 2 * E.len b + 1) d.1 (arrTgt d.2)

/-- Source of a cross incidence. -/
def crossSrc (d : Σ a, Pos (E.len (G.src a))) : Fin (sig G.n fun b => 2 * E.len b + 1) :=
  sigEnc G.n (fun b => 2 * E.len b + 1) (G.src d.1) d.2

/-- Target of a cross incidence. -/
def crossTgt (d : Σ a, Pos (E.len (G.src a))) : Fin (sig G.n fun b => 2 * E.len b + 1) :=
  sigEnc G.n (fun b => 2 * E.len b + 1) (G.tgt d.1) (φ d.1 d.2)

/-- **The total poset** of `E`, presented by fibre legs and cross incidences. -/
def total : Graph where
  n := sig G.n fun b => 2 * E.len b + 1
  na := E.nLeg + E.nCross
  src e :=
    if h : e.val < E.nLeg then E.legSrc (sigDec G.n (fun b => 2 * E.len b) ⟨e.val, h⟩)
    else E.crossSrc (sigDec G.na (fun a => 2 * E.len (G.src a) + 1) ⟨e.val - E.nLeg, by
      have := e.isLt; show e.val - E.nLeg < E.nCross; omega⟩)
  tgt e :=
    if h : e.val < E.nLeg then E.legTgt (sigDec G.n (fun b => 2 * E.len b) ⟨e.val, h⟩)
    else E.crossTgt φ (sigDec G.na (fun a => 2 * E.len (G.src a) + 1) ⟨e.val - E.nLeg, by
      have := e.isLt; show e.val - E.nLeg < E.nCross; omega⟩)

/-- The element `(b, p)` of the total poset. -/
def elt (b : Fin G.n) (p : Pos (E.len b)) : Fin (E.total φ).n :=
  sigEnc G.n (fun b => 2 * E.len b + 1) b p

/-- The fibre leg number `i` of fibre `b` (`2j : r_j → s_j`, `2j+1 : r_{j+1} → s_j`). -/
def leg (b : Fin G.n) (i : Fin (2 * E.len b)) : Fin (E.total φ).na :=
  ⟨(sigEnc G.n (fun b => 2 * E.len b) b i).val,
    Nat.lt_of_lt_of_le (sigEnc G.n (fun b => 2 * E.len b) b i).isLt (Nat.le_add_right _ _)⟩

/-- The cross incidence at source position `x` over the base arrow `a`. -/
def cross (a : Fin G.na) (x : Pos (E.len (G.src a))) : Fin (E.total φ).na :=
  ⟨E.nLeg + (sigEnc G.na (fun a => 2 * E.len (G.src a) + 1) a x).val,
    Nat.add_lt_add_left (sigEnc G.na (fun a => 2 * E.len (G.src a) + 1) a x).isLt _⟩

theorem total_src_leg (b : Fin G.n) (i : Fin (2 * E.len b)) :
    (E.total φ).src (E.leg φ b i) = E.elt φ b (arrSrc i) := by
  have h : (E.leg φ b i).val < E.nLeg := (sigEnc G.n (fun b => 2 * E.len b) b i).isLt
  simp only [total, h, ↓reduceDIte]
  exact congrArg E.legSrc (sigDec_eq_of_val rfl)

theorem total_tgt_leg (b : Fin G.n) (i : Fin (2 * E.len b)) :
    (E.total φ).tgt (E.leg φ b i) = E.elt φ b (arrTgt i) := by
  have h : (E.leg φ b i).val < E.nLeg := (sigEnc G.n (fun b => 2 * E.len b) b i).isLt
  simp only [total, h, ↓reduceDIte]
  exact congrArg E.legTgt (sigDec_eq_of_val rfl)

theorem total_src_cross (a : Fin G.na) (x : Pos (E.len (G.src a))) :
    (E.total φ).src (E.cross φ a x) = E.elt φ (G.src a) x := by
  have h : ¬ (E.cross φ a x).val < E.nLeg := by simp only [cross]; omega
  simp only [total, h, ↓reduceDIte]
  exact congrArg E.crossSrc (sigDec_eq_of_val (by simp [cross]))

theorem total_tgt_cross (a : Fin G.na) (x : Pos (E.len (G.src a))) :
    (E.total φ).tgt (E.cross φ a x) = E.elt φ (G.tgt a) (φ a x) := by
  have h : ¬ (E.cross φ a x).val < E.nLeg := by simp only [cross]; omega
  simp only [total, h, ↓reduceDIte]
  exact congrArg (E.crossTgt φ) (sigDec_eq_of_val (by simp [cross]))

theorem elt_injective {b b' : Fin G.n} {p : Pos (E.len b)} {p' : Pos (E.len b')}
    (h : E.elt φ b p = E.elt φ b' p') : (⟨b, p⟩ : Σ b, Pos (E.len b)) = ⟨b', p'⟩ :=
  sigEnc_injective h

theorem cross_injective {a a' : Fin G.na} {x : Pos (E.len (G.src a))} {x' : Pos (E.len (G.src a'))}
    (h : E.cross φ a x = E.cross φ a' x') :
    (⟨a, x⟩ : Σ a, Pos (E.len (G.src a))) = ⟨a', x'⟩ := by
  apply sigEnc_injective
  apply Fin.ext
  have := congrArg Fin.val h
  simp only [cross] at this
  omega

theorem leg_ne_cross (b : Fin G.n) (i : Fin (2 * E.len b)) (a : Fin G.na)
    (x : Pos (E.len (G.src a))) : E.leg φ b i ≠ E.cross φ a x := by
  intro h
  have h1 : (E.leg φ b i).val < E.nLeg := (sigEnc G.n (fun b => 2 * E.len b) b i).isLt
  have h2 : ¬ (E.cross φ a x).val < E.nLeg := by simp only [cross]; omega
  rw [h] at h1
  exact h2 h1

end GBundle

/-! ## The classifying level with cross labels -/

/-- Objects of `BX M`: labelled intervals of any length.  (A `def`, not an `abbrev`,
so that instance search does not unfold iterated `BX`.) -/
def BXObj (M : Level) : Type := Σ k, LInt M k

/-- Morphisms of `BX M`: `(source, target, singular function values, cross labels at the
source positions)`. -/
def BXMor (M : Level) : Type := BXObj M × BXObj M × List ℕ × List M.Mor

/-- A cast-free code of a `BX` object, so that equality reduces in the kernel. -/
def BXObj.code {M : Level} (x : BXObj M) : ℕ × List M.Obj × List M.Mor × List M.Mor :=
  (x.1, List.ofFn x.2.obj, List.ofFn x.2.fwd, List.ofFn x.2.bwd)

theorem BXObj.code_injective {M : Level} : Function.Injective (BXObj.code (M := M)) := by
  rintro ⟨k, X⟩ ⟨k', X'⟩ h
  simp only [BXObj.code, Prod.mk.injEq] at h
  obtain ⟨rfl, h1, h2, h3⟩ := h
  have e : X = X' := LInt.ext (List.ofFn_injective h1) (List.ofFn_injective h2)
    (List.ofFn_injective h3)
  rw [e]

instance {M : Level} [DecidableEq M.Obj] [DecidableEq M.Mor] : DecidableEq (BXObj M) :=
  fun x y => decidable_of_iff (x.code = y.code) BXObj.code_injective.eq_iff
instance {M : Level} [DecidableEq M.Obj] [DecidableEq M.Mor] : DecidableEq (BXMor M) :=
  inferInstanceAs (DecidableEq (BXObj M × BXObj M × List ℕ × List M.Mor))

/-- Build a morphism of `BX M`. -/
def BXMor.mk {M : Level} (s t : BXObj M) (f : List ℕ) (c : List M.Mor) : BXMor M := (s, t, f, c)

theorem BXMor.mk_eq_mk_iff {M : Level} {s t s' t' : BXObj M} {f f' : List ℕ} {c c' : List M.Mor} :
    BXMor.mk s t f c = BXMor.mk s' t' f' c' ↔ s = s' ∧ t = t' ∧ f = f' ∧ c = c' := by
  show ((s, t, f, c) : BXObj M × BXObj M × List ℕ × List M.Mor) = (s', t', f', c') ↔ _
  simp only [Prod.mk.injEq]

/-- **The classifying level with cross labels.**  The identity of `x` has the identity
singular function and the identity of `M` at every position. -/
abbrev BX (M : Level) : Level where
  Obj := BXObj M
  Mor := BXMor M
  src f := f.1
  tgt f := f.2.1
  id x := BXMor.mk x x (List.range x.1) (List.ofFn fun p : Pos x.1 => M.id (x.2.obj p))
  comp f g := BXMor.mk f.1 g.2.1 (f.2.2.1.map fun i => g.2.2.1.getD i 0) f.2.2.2
  ObjOK _ := True
  MorOK _ := True

variable {M : Level}

instance [DecidableEq M.Obj] [DecidableEq M.Mor] : DecidableEq (BX M).Obj :=
  inferInstanceAs (DecidableEq (BXObj M))
instance [DecidableEq M.Obj] [DecidableEq M.Mor] : DecidableEq (BX M).Mor :=
  inferInstanceAs (DecidableEq (BXMor M))

/-! ## Reclassification -/

section
variable {G : Graph} {E : GBundle G} {φ : E.CrossTgt} {Y : GBundle (E.total φ)}
  {X : Y.toO.Labels M} {cr : Y.toO.Cross M}

/-- The coarse fibre over an element of the total poset. -/
def fibObjX (c : LBCoarsening Y.toO X cr) (i : Fin (E.total φ).n) : BXObj M :=
  (⟨(c.fib i).m, stripX (c.fib i).tgt⟩ : Σ k, LInt M k)

/-- The coarse singular function over an arrow, as a list of values. -/
def singListX (c : LBCoarsening Y.toO X cr) (e : Fin (E.total φ).na) : List ℕ :=
  (List.finRange (c.fib ((E.total φ).src e)).m).map fun j => (c.coarseSing e j).val

/-- The coarse cross labels over an arrow. -/
def crossListX (c : LBCoarsening Y.toO X cr) (e : Fin (E.total φ).na) : List M.Mor :=
  List.ofFn (c.coarseCross e)

/-- The label of an arrow of the total poset: the coarse data over it. -/
def morLab (c : LBCoarsening Y.toO X cr) (e : Fin (E.total φ).na) : (BX M).Mor :=
  BXMor.mk (fibObjX c ((E.total φ).src e)) (fibObjX c ((E.total φ).tgt e)) (singListX c e)
    (crossListX c e)

/-- **Reclassification, fibre labels**: the coarse top bundle as a `BX M`-labelling of
the fibres of `E`. -/
def reclassX (c : LBCoarsening Y.toO X cr) : E.toO.Labels (BX M) := fun b =>
  { obj := fun p => fibObjX c (E.elt φ b p)
    fwd := fun (j : Fin (E.len b)) => morLab c (E.leg φ b ⟨2 * j.val, by omega⟩)
    bwd := fun (j : Fin (E.len b)) => morLab c (E.leg φ b ⟨2 * j.val + 1, by omega⟩) }

/-- **Reclassification, cross labels.** -/
def reclassCr (c : LBCoarsening Y.toO X cr) : E.toO.Cross (BX M) := fun a x =>
  morLab c (E.cross φ a x)

theorem morLab_leg_fwd (c : LBCoarsening Y.toO X cr) (b : Fin G.n) (j : Fin (E.len b)) :
    morLab c (E.leg φ b ⟨2 * j.val, by omega⟩) =
      BXMor.mk (fibObjX c (E.elt φ b (rPos j.castSucc))) (fibObjX c (E.elt φ b (sPos j)))
        (singListX c (E.leg φ b ⟨2 * j.val, by omega⟩))
        (crossListX c (E.leg φ b ⟨2 * j.val, by omega⟩)) := by
  simp only [morLab, GBundle.total_src_leg, GBundle.total_tgt_leg, arrSrc_fwd, arrTgt_fwd]

theorem morLab_leg_bwd (c : LBCoarsening Y.toO X cr) (b : Fin G.n) (j : Fin (E.len b)) :
    morLab c (E.leg φ b ⟨2 * j.val + 1, by omega⟩) =
      BXMor.mk (fibObjX c (E.elt φ b (rPos j.succ))) (fibObjX c (E.elt φ b (sPos j)))
        (singListX c (E.leg φ b ⟨2 * j.val + 1, by omega⟩))
        (crossListX c (E.leg φ b ⟨2 * j.val + 1, by omega⟩)) := by
  simp only [morLab, GBundle.total_src_leg, GBundle.total_tgt_leg, arrSrc_bwd, arrTgt_bwd]

/-- An arrow label is an identity of `BX M` iff both coarse fibres are `z`, the coarse
singular function is the identity and the coarse cross labels are identities. -/
theorem morLab_eq_id_iff (c : LBCoarsening Y.toO X cr) (e : Fin (E.total φ).na) (z : BXObj M) :
    morLab c e = (BX M).id z ↔
      fibObjX c ((E.total φ).src e) = z ∧ fibObjX c ((E.total φ).tgt e) = z ∧
        singListX c e = List.range z.1 ∧
        crossListX c e = List.ofFn fun p : Pos z.1 => M.id (z.2.obj p) := by
  exact BXMor.mk_eq_mk_iff

/-- **Trivially labelled singulars of the reclassified bundle**: the three coarse fibres
agree and the coarse data over both legs is the identity. -/
theorem reclassX_triv_iff (c : LBCoarsening Y.toO X cr) (b : Fin G.n) (j : Fin (E.len b)) :
    (reclassX c b).Triv j ↔
      fibObjX c (E.elt φ b (rPos j.castSucc)) = fibObjX c (E.elt φ b (sPos j)) ∧
        fibObjX c (E.elt φ b (rPos j.succ)) = fibObjX c (E.elt φ b (sPos j)) ∧
        morLab c (E.leg φ b ⟨2 * j.val, by omega⟩) = (BX M).id (fibObjX c (E.elt φ b (sPos j))) ∧
        morLab c (E.leg φ b ⟨2 * j.val + 1, by omega⟩) =
          (BX M).id (fibObjX c (E.elt φ b (sPos j))) := Iff.rfl

/-- **Pins of the reclassified bundle**: an unpinned singular has the same coarse data
over the cross incidences at `r_j`, `s_j` and `r_{j+1}` of every outgoing arrow. -/
theorem pin_reclass_eq_false_iff [DecidableEq M.Obj] [DecidableEq M.Mor]
    (c : LBCoarsening Y.toO X cr) (b : Fin G.n) (j : Fin (E.len b)) :
    E.toO.pin (reclassCr c) b j = false ↔
      ∀ a (h : G.src a = b),
        morLab c (E.cross φ a (Fin.cast (by rw [h]) (rPos j.castSucc))) =
            morLab c (E.cross φ a (Fin.cast (by rw [h]) (sPos j))) ∧
          morLab c (E.cross φ a (Fin.cast (by rw [h]) (rPos j.succ))) =
            morLab c (E.cross φ a (Fin.cast (by rw [h]) (sPos j))) := by
  rw [OBundle.pin_eq_false_iff, OBundle.crossAt_eq_iff, OBundle.crossAt_eq_iff]
  exact ⟨fun ⟨h1, h2⟩ a h => ⟨h1 a h, h2 a h⟩,
    fun H => ⟨fun a h => (H a h).1, fun a h => (H a h).2⟩⟩

end

end Diagram.Theory.Normalize
