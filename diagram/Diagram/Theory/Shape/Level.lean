module

public import Mathlib.Order.Fin.Basic
public import Mathlib.Data.List.Count

/-!
# Diagram.Theory.Shape.Level — the mathematical model

The specification of iterated labelled zigzags, independent of the code in
`Diagram.Core` (PLAN §7.1 K0).

A `Level` is a dimension's worth of data presented as a typed graph: objects,
morphisms with **typed source and target maps**, identities, a (diagrammatic)
composition, and validity predicates.  `Level.zz` is the zigzag construction
`Z(−)` of Reutter–Vicary/Heidemann–Reutter–Vicary, and `Level.iter L n` is
`Zⁿ(L)`: the dimension-indexed family.  Objects of `Zⁿ(L)` are `n`-diagrams
labelled in `L`; their source and target are typed `(n-1)`-diagrams.

Everything is **dense**: a zigzag stores all `k+1` regular and `k` singular
objects and both legs of every cospan; a zigzag map stores its monotone
singular map `Fin k → Fin k'`, the induced dual regular map `Fin (k'+1) → Fin (k+1)`,
a component for every singular height of the domain and every regular height of
the codomain.  This is the HRV definition (`2205.08952`, Def. zigzag-map,
`:509–559`), with general regular components; the RV/homotopy-rs globular maps
are those with identity regular components (`ZMap.Globular`).

Conventions (PLAN §2.2): a zigzag of length `k` has `k` singular and `k+1`
regular heights; length `0` is allowed.  `comp f g` is `f ≫ g`.  Morphisms are
data plus a separate validity predicate, so the five relations of §2.2 stay
apart: `=` on `Obj` is structural equality of dense models only.
-/

@[expose] public section

namespace Diagram.Theory.Shape

/-- One dimension of data: a typed graph with identities, composition and
validity predicates.  No laws are imposed here; the laws a base level satisfies
are separate hypotheses of the theorems that need them. -/
structure Level where
  Obj : Type
  Mor : Type
  src : Mor → Obj
  tgt : Mor → Obj
  id : Obj → Mor
  /-- Diagrammatic composite `f ≫ g`; meaningful when `tgt f = src g`. -/
  comp : Mor → Mor → Mor
  ObjOK : Obj → Prop
  MorOK : Mor → Prop

/-- The Wraith dual of a singular map: target regular height `i` is sent to the
number of source singular heights strictly below it.  For monotone `f` this is
HRV's `min ({j | f j ≥ i} ∪ {n})`. -/
def regDual {n m : ℕ} (f : Fin n → Fin m) (i : Fin (m + 1)) : Fin (n + 1) :=
  ⟨(List.ofFn f).countP (fun j => decide (j.val < i.val)), by
    have := List.countP_le_length (p := fun j : Fin m => decide (j.val < i.val)) (l := List.ofFn f)
    simp only [List.length_ofFn] at this
    omega⟩

variable (L : Level)

/-- A zigzag of length `len` in `L`: `r₀ → s₀ ← r₁ → ⋯ ← r_len`. -/
structure Zigzag where
  len : ℕ
  reg : Fin (len + 1) → L.Obj
  sing : Fin len → L.Obj
  fwd : Fin len → L.Mor
  bwd : Fin len → L.Mor

namespace Zigzag

variable {L}

/-- Source boundary: the first regular object. -/
def source (X : Zigzag L) : L.Obj := X.reg 0

/-- Target boundary: the last regular object. -/
def target (X : Zigzag L) : L.Obj := X.reg (Fin.last X.len)

/-- Validity: all objects and legs valid, legs typed `rᵢ → sᵢ ← rᵢ₊₁`. -/
structure OK (X : Zigzag L) : Prop where
  reg_ok : ∀ i, L.ObjOK (X.reg i)
  sing_ok : ∀ i, L.ObjOK (X.sing i)
  fwd_ok : ∀ i, L.MorOK (X.fwd i)
  bwd_ok : ∀ i, L.MorOK (X.bwd i)
  fwd_src : ∀ i, L.src (X.fwd i) = X.reg i.castSucc
  fwd_tgt : ∀ i, L.tgt (X.fwd i) = X.sing i
  bwd_src : ∀ i, L.src (X.bwd i) = X.reg i.succ
  bwd_tgt : ∀ i, L.tgt (X.bwd i) = X.sing i

/-- The identity zigzag of length 0 on an object. -/
def identity (a : L.Obj) : Zigzag L where
  len := 0
  reg := fun _ => a
  sing := Fin.elim0
  fwd := Fin.elim0
  bwd := Fin.elim0

/-- The weak unit: one cospan of identities. -/
def weakUnit (a : L.Obj) : Zigzag L where
  len := 1
  reg := fun _ => a
  sing := fun _ => a
  fwd := fun _ => L.id a
  bwd := fun _ => L.id a

end Zigzag

/-- A dense zigzag map (HRV), as data. -/
structure ZMap where
  dom : Zigzag L
  cod : Zigzag L
  sing : Fin dom.len → Fin cod.len
  reg : Fin (cod.len + 1) → Fin (dom.len + 1)
  singC : Fin dom.len → L.Mor
  regC : Fin (cod.len + 1) → L.Mor

namespace ZMap

variable {L}

/-- Validity of a dense zigzag map: monotone singular map, regular map its Wraith
dual, typed components, and the HRV commutativity conditions stated without
dependent indexing:

* `left`: if `j` is the first element of the fibre over `i`, the square
  `r_j → s_j → s'_i = r_j → r'_i → s'_i` commutes;
* `right`: if `j` is the last element, the analogous square with backward legs;
* `inner`: adjacent elements of one fibre give equal composites
  `r_{j+1} → s_j → s'_i = r_{j+1} → s_{j+1} → s'_i`;
* `empty`: over an empty fibre the triangle `r_p → r'_i → s'_i ← r'_{i+1} ← r_p`
  commutes. -/
structure OK (f : ZMap L) : Prop where
  dom_ok : f.dom.OK
  cod_ok : f.cod.OK
  mono : Monotone f.sing
  reg_eq : f.reg = regDual f.sing
  singC_ok : ∀ j, L.MorOK (f.singC j)
  regC_ok : ∀ i, L.MorOK (f.regC i)
  singC_src : ∀ j, L.src (f.singC j) = f.dom.sing j
  singC_tgt : ∀ j, L.tgt (f.singC j) = f.cod.sing (f.sing j)
  regC_src : ∀ i, L.src (f.regC i) = f.dom.reg (f.reg i)
  regC_tgt : ∀ i, L.tgt (f.regC i) = f.cod.reg i
  left : ∀ (i : Fin f.cod.len) (j : Fin f.dom.len), f.reg i.castSucc = j.castSucc →
    f.sing j = i → L.comp (f.dom.fwd j) (f.singC j) = L.comp (f.regC i.castSucc) (f.cod.fwd i)
  right : ∀ (i : Fin f.cod.len) (j : Fin f.dom.len), f.reg i.succ = j.succ →
    f.sing j = i → L.comp (f.dom.bwd j) (f.singC j) = L.comp (f.regC i.succ) (f.cod.bwd i)
  inner : ∀ j j' : Fin f.dom.len, j'.val = j.val + 1 → f.sing j = f.sing j' →
    L.comp (f.dom.bwd j) (f.singC j) = L.comp (f.dom.fwd j') (f.singC j')
  empty : ∀ i : Fin f.cod.len, f.reg i.castSucc = f.reg i.succ →
    L.comp (f.regC i.castSucc) (f.cod.fwd i) = L.comp (f.regC i.succ) (f.cod.bwd i)

/-- Globular (RV/homotopy-rs) maps: regular slices are identities. -/
def Globular (f : ZMap L) : Prop :=
  ∀ i, f.cod.reg i = f.dom.reg (f.reg i) ∧ f.regC i = L.id (f.dom.reg (f.reg i))

/-- Identity map. -/
def id (X : Zigzag L) : ZMap L where
  dom := X
  cod := X
  sing := fun j => j
  reg := fun i => i
  singC := fun j => L.id (X.sing j)
  regC := fun i => L.id (X.reg i)

/-- Composite `f ≫ g` (data level; meaningful when `f.cod = g.dom`).  Singular
maps compose covariantly, regular maps contravariantly:
`(f ≫ g)(sⱼ) = f(sⱼ) ≫ g(s_{f j})`, `(f ≫ g)(rᵢ) = f(r_{g i}) ≫ g(rᵢ)`. -/
def comp (f g : ZMap L) : ZMap L :=
  if h : f.cod.len = g.dom.len then
    { dom := f.dom
      cod := g.cod
      sing := fun j => g.sing (Fin.cast h (f.sing j))
      reg := fun i => f.reg (Fin.cast (by omega) (g.reg i))
      singC := fun j => L.comp (f.singC j) (g.singC (Fin.cast h (f.sing j)))
      regC := fun i => L.comp (f.regC (Fin.cast (by omega) (g.reg i))) (g.regC i) }
  else f

end ZMap

/-- The zigzag construction `Z(L)`. -/
def Level.zz : Level where
  Obj := Zigzag L
  Mor := ZMap L
  src := ZMap.dom
  tgt := ZMap.cod
  id := ZMap.id
  comp := ZMap.comp
  ObjOK := Zigzag.OK
  MorOK := ZMap.OK

/-- `Zⁿ(L)`: `n`-diagrams labelled in `L`. -/
def Level.iter : ℕ → Level
  | 0 => L
  | n + 1 => (Level.iter n).zz

/-- An `n`-diagram labelled in `L`. -/
abbrev NDiagram (n : ℕ) : Type := (L.iter n).Obj

/-- Typed boundaries: an `(n+1)`-diagram has an `n`-dimensional source and target. -/
def NDiagram.source {n : ℕ} (X : NDiagram L (n + 1)) : NDiagram L n := Zigzag.source X
def NDiagram.target {n : ℕ} (X : NDiagram L (n + 1)) : NDiagram L n := Zigzag.target X

/-- Thin labels: a preorder as a level (RV's typed diagrams take the label poset
with `l ≤ l'` iff `l = l'` or `dim l < dim l'`). -/
def Level.ofPreorder (P : Type) [Preorder P] : Level where
  Obj := P
  Mor := P × P
  src := Prod.fst
  tgt := Prod.snd
  id a := (a, a)
  comp f g := (f.1, g.2)
  ObjOK _ := True
  MorOK f := f.1 ≤ f.2

/-! ## Basic facts -/

section Facts

variable {L}

theorem regDual_zero {n m : ℕ} (f : Fin n → Fin m) : regDual f 0 = 0 := by
  ext; simp [regDual]

theorem regDual_last {n m : ℕ} (f : Fin n → Fin m) : regDual f (Fin.last m) = Fin.last n := by
  ext
  simp only [regDual, Fin.val_last]
  rw [List.countP_eq_length.mpr (by simp)]
  simp

theorem regDual_mono {n m : ℕ} (f : Fin n → Fin m) : Monotone (regDual f) := by
  intro i i' h
  simp only [regDual, Fin.mk_le_mk]
  apply List.countP_mono_left
  intro x _ hx
  simp only [decide_eq_true_eq] at hx ⊢
  exact lt_of_lt_of_le hx h

theorem countP_lt_ofFn_id (n i : ℕ) :
    (List.ofFn (fun j : Fin n => j)).countP (fun j => decide (j.val < i)) = min i n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ_last, List.countP_append]
    have : (List.ofFn fun j : Fin n => j.castSucc).countP (fun j : Fin (n + 1) => decide (j.val < i)) =
        (List.ofFn (fun j : Fin n => j)).countP (fun j => decide (j.val < i)) := by
      have e : (List.ofFn fun j : Fin n => j.castSucc) =
          (List.ofFn (fun j : Fin n => j)).map Fin.castSucc := by
        simp [List.map_ofFn]; rfl
      rw [e, List.countP_map]; rfl
    rw [this, ih]
    by_cases h : n < i <;> simp [h] <;> omega

/-- The Wraith dual of the identity is the identity. -/
theorem regDual_id (n : ℕ) : regDual (fun j : Fin n => j) = fun i => i := by
  funext i
  ext
  simp only [regDual, countP_lt_ofFn_id]
  omega

theorem id_fwd_aux (X : Zigzag L) (hX : X.OK)
    (hl : ∀ g, L.comp (L.id (L.src g)) g = g) (hr : ∀ g, L.comp g (L.id (L.tgt g)) = g)
    (j : Fin X.len) :
    L.comp (X.fwd j) (L.id (X.sing j)) = L.comp (L.id (X.reg j.castSucc)) (X.fwd j) := by
  rw [← hX.fwd_tgt j, ← hX.fwd_src j, hr, hl]

theorem id_bwd_aux (X : Zigzag L) (hX : X.OK)
    (hl : ∀ g, L.comp (L.id (L.src g)) g = g) (hr : ∀ g, L.comp g (L.id (L.tgt g)) = g)
    (j : Fin X.len) :
    L.comp (X.bwd j) (L.id (X.sing j)) = L.comp (L.id (X.reg j.succ)) (X.bwd j) := by
  rw [← hX.bwd_tgt j, ← hX.bwd_src j, hr, hl]

/-- The identity map is valid on a valid zigzag of a level with lawful identities. -/
theorem ZMap.id_ok (X : Zigzag L) (hX : X.OK)
    (hid_ok : ∀ a, L.MorOK (L.id a)) (hsrc : ∀ a, L.src (L.id a) = a) (htgt : ∀ a, L.tgt (L.id a) = a)
    (hl : ∀ g, L.comp (L.id (L.src g)) g = g) (hr : ∀ g, L.comp g (L.id (L.tgt g)) = g) :
    (ZMap.id X).OK where
  dom_ok := hX
  cod_ok := hX
  mono := fun _ _ h => h
  reg_eq := (regDual_id X.len).symm
  singC_ok _ := hid_ok _
  regC_ok _ := hid_ok _
  singC_src _ := hsrc _
  singC_tgt _ := htgt _
  regC_src _ := hsrc _
  regC_tgt _ := htgt _
  left i j _ h₂ := by
    obtain rfl : j = i := h₂
    exact id_fwd_aux X hX hl hr j
  right i j _ h₂ := by
    obtain rfl : j = i := h₂
    exact id_bwd_aux X hX hl hr j
  inner j j' h₁ h₂ := by
    change j = j' at h₂
    subst h₂; omega
  empty i h := by
    change i.castSucc = i.succ at h
    exact absurd (congrArg Fin.val h) (by simp)

end Facts

end Diagram.Theory.Shape
