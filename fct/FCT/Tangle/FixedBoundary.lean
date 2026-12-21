module

public import FCT.Tangle.Splice
public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal

/-!
# Fixed-boundary zigzags and the double cone (Wei Def 4.20, Constr 4.21)

For objects `s t : C`, the **fixed-boundary category** `Zig.Ends s t` (Wei's thesis Def 4.20; TT
`FixedBoundaryIntervals.lean` `Ends`, `Fixes`; statements only) has as objects the zigzags in `C`
whose first regular label is `s` and whose last is `t`, and as morphisms the maps of zigzags whose
bottom and top slices are the identities under these equalities.

The **double cone** `Zig.cone s t hV` on a terminal object `V` is the zigzag `s → V ← t` of length
one.  It is terminal in `Ends s t` (`Zig.isTerminalCone`, W `isTerminal`): a map into it has the
constant singular map into `Fin 1`, its cross labels into the apex are maps into `V`, and its cross
labels into the two regular ends are pinned by the boundary condition.  A fixed-boundary zigzag of
length one whose apex is labelled `V` is the double cone (`Zig.eq_cone_of_apex`, W
`eq_cone_of_apex`).

Iterating, `Zig.Boundary n C` (W `RecursiveDoubleCone.Boundary`) records a sequence of boundary
conditions, starting from `Bool`, each a pair of objects of the previous fixed-boundary category.
Each such category has a terminal object, the iterated double cone (`Zig.Boundary.terminal`, W
`terminalObject`, Constr 4.21 in classifier coordinates).  Its cells (`Zig.Boundary.Cell`), and the
incidence of cells across maps (`Related`), give the recognition of the iterated double cone: an
object with a top cell of signature zero that is marked is the iterated double cone
(`Zig.Boundary.eq_terminal_of_marked_zero_apex`, W `eq_terminal_of_marked_zero_apex`).

## Main declarations

* `Zig.Hom.Fixes`, `Zig.Ends`, its category instance, `Zig.Ends.hom_ext`.
* `Zig.coneLabel`, `Zig.cone`, `Zig.toCone`, **`Zig.isTerminalCone`**, `Zig.eq_cone_of_apex`.
* `Zig.Boundary`, `Boundary.terminal`, `Boundary.Cell`, `Boundary.Related`, `Boundary.apex`,
  `Boundary.related_apex`, `Boundary.apex_top`, `Boundary.apex_marked_zero`,
  **`Boundary.eq_terminal_of_marked_zero_apex`**.
-/

@[expose] public section

namespace FCT.Truss

open CategoryTheory CategoryTheory.Limits Coord
open Diagram.Theory.Shape (regDual)

universe u₁ v₁

namespace Coord

variable {k l : ℕ}

/-- The Wraith dual of any singular map sends the first regular element to the first. -/
lemma regDual_zero' (g : Fin k →o Fin l) : regDual g 0 = 0 :=
  regDual_eq_of g 0 0 (fun j hj => by simp at hj) (fun j _ => by simp)

/-- The Wraith dual of any singular map sends the last regular element to the last. -/
lemma regDual_last' (g : Fin k →o Fin l) : regDual g (Fin.last l) = Fin.last k :=
  regDual_eq_of g _ _ (fun j _ => by simp only [Fin.val_last]; exact (g j).isLt)
    (fun j hj => by simp only [Fin.val_last] at hj; omega)

/-- In `Open 1` every element lies below the apex. -/
lemma Open.le_apex (c : Open 1) : c ≤ Open.sing 0 := by
  rw [Open.le_iff]
  simp only [Open.sing_val, Fin.val_zero]
  have := c.idx.isLt
  omega

/-- In `Open 1`, arrows into an element other than the apex are identities. -/
lemma Open.eq_of_le_of_ne_apex {c d : Open 1} (h : c ≤ d) (hd : d.idx.val ≠ 1) : c = d := by
  rw [Open.le_iff] at h
  rw [Open.ext_iff']
  omega

end Coord

namespace Zig

variable {C : Type u₁} [Category.{v₁} C]

open Hom

/-! ### The fixed-boundary category -/

/-- A map of zigzags **fixes** given equalities of its end labels if its bottom and top slices
are the identities under them. -/
def Hom.Fixes {X Y : Zig C} {s t : C} (bX : X.reg 0 = s) (tX : X.reg (Fin.last X.len) = t)
    (bY : Y.reg 0 = s) (tY : Y.reg (Fin.last Y.len) = t) (f : X ⟶ Y) : Prop :=
  botSlice f = eqToHom (bX.trans bY.symm) ∧ topSlice f = eqToHom (tX.trans tY.symm)

/-- A **zigzag with fixed ends** `s` and `t` (Wei Def 4.20). -/
structure Ends (s t : C) where
  /-- The underlying zigzag. -/
  zig : Zig C
  /-- The first regular label is `s`. -/
  bot : zig.reg 0 = s
  /-- The last regular label is `t`. -/
  top : zig.reg (Fin.last zig.len) = t

namespace Ends

variable {s t : C}

lemma fixes_id (X : Ends s t) : Fixes X.bot X.top X.bot X.top (𝟙 X.zig) := by
  constructor
  · rw [botSlice_id]; simp
  · rw [topSlice_id]; simp

lemma fixes_comp {X Y Z : Ends s t} {f : X.zig ⟶ Y.zig} {g : Y.zig ⟶ Z.zig}
    (hf : Fixes X.bot X.top Y.bot Y.top f) (hg : Fixes Y.bot Y.top Z.bot Z.top g) :
    Fixes X.bot X.top Z.bot Z.top (f ≫ g) := by
  constructor
  · rw [botSlice_comp, hf.1, hg.1]; simp
  · rw [topSlice_comp, hf.2, hg.2]; simp

/-- **The fixed-boundary category** `Ends s t`: maps of zigzags that are the identity on both
ends. -/
noncomputable instance category : Category.{max u₁ v₁} (Ends s t) where
  Hom X Y := {f : X.zig ⟶ Y.zig // Fixes X.bot X.top Y.bot Y.top f}
  id X := ⟨𝟙 X.zig, fixes_id X⟩
  comp f g := ⟨f.1 ≫ g.1, fixes_comp f.2 g.2⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

@[ext] lemma hom_ext {X Y : Ends s t} {f g : X ⟶ Y} (h : f.1 = g.1) : f = g := Subtype.ext h

@[simp] lemma id_val (X : Ends s t) : (𝟙 X : X ⟶ X).1 = 𝟙 X.zig := rfl

@[simp] lemma comp_val {X Y Z : Ends s t} (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).1 = f.1 ≫ g.1 := rfl

/-- The forgetful functor to zigzags. -/
noncomputable def forget (s t : C) : Ends s t ⥤ Zig C where
  obj X := X.zig
  map f := f.1

end Ends

/-! ### The double cone -/

section Cone

variable {s t V : C}

/-- The labels of the double cone `s → V ← t` on `Open 1`. -/
def coneObj (s t V : C) (c : Open 1) : C :=
  if c.idx.val = 0 then s else if c.idx.val = 1 then V else t

omit [Category.{v₁} C] in
lemma coneObj_apex {c : Open 1} (hc : c.idx.val = 1) : coneObj s t V c = V := by
  simp [coneObj, hc]

def isTerminal_coneObj (hV : IsTerminal V) {c : Open 1} (hc : c.idx.val = 1) :
    IsTerminal (coneObj s t V c) :=
  hV.ofIso (eqToIso (coneObj_apex hc).symm)

/-- The arrows of the double cone: into the apex the unique map, elsewhere identities. -/
noncomputable def coneMap (hV : IsTerminal V) {c d : Open 1} (h : c ≤ d) :
    coneObj s t V c ⟶ coneObj s t V d :=
  if hd : d.idx.val = 1 then (isTerminal_coneObj hV hd).from _
  else eqToHom (congrArg _ (Open.eq_of_le_of_ne_apex h hd))

/-- The label of the double cone. -/
noncomputable def coneLabel (s t : C) (hV : IsTerminal V) : Open 1 ⥤ C where
  obj := coneObj s t V
  map f := coneMap hV (leOfHom f)
  map_id c := by
    by_cases hc : c.idx.val = 1
    · exact (isTerminal_coneObj hV hc).hom_ext _ _
    · simp [coneMap, hc]
  map_comp {c d e} f g := by
    by_cases he : e.idx.val = 1
    · exact (isTerminal_coneObj hV he).hom_ext _ _
    · obtain rfl := Open.eq_of_le_of_ne_apex (leOfHom g) he
      obtain rfl := Open.eq_of_le_of_ne_apex (leOfHom f) he
      simp [coneMap, he]

/-- **The double cone** `s → V ← t` on a terminal object `V`, as a zigzag with fixed ends. -/
noncomputable def cone (s t : C) (hV : IsTerminal V) : Ends s t where
  zig := ⟨1, coneLabel s t hV⟩
  bot := by show coneObj s t V (Open.reg 0) = s; simp [coneObj]
  top := by show coneObj s t V (Open.reg (Fin.last 1)) = t; simp [coneObj]

lemma cone_len (hV : IsTerminal V) : (cone s t hV).zig.len = 1 := rfl

def isTerminal_cone_sing (hV : IsTerminal V) (m : Fin 1) :
    IsTerminal ((cone s t hV).zig.label.obj (Open.sing m)) :=
  isTerminal_coneObj (s := s) (t := t) (c := Open.sing m) hV (by simp [Open.sing_val])

/-- Maps of zigzags into the double cone are determined by their bottom and top slices. -/
lemma hom_ext_cone (hV : IsTerminal V) {X : Zig C} {f g : X ⟶ (cone s t hV).zig}
    (hb : botSlice f = botSlice g) (ht : topSlice f = topSlice g) : f = g := by
  have hfs : fs f = fs g := OrderHom.ext _ _ (funext fun j => Subsingleton.elim (α := Fin 1) _ _)
  refine Hom.ext' (by rw [bord_eq f, bord_eq g, hfs]) fun a b hab hab' => ?_
  rcases Open.cases b with ⟨i, rfl⟩ | ⟨m, rfl⟩
  · rcases Open.cases a with ⟨p, rfl⟩ | ⟨j, rfl⟩
    · have hp := regDual_of_openRel_reg (fs f) ((rel_iff f _ _).1 hab)
      have hi : i.val = 0 ∨ i.val = 1 := by have := i.isLt; change i.val < 2 at this; omega
      rcases hi with hi | hi
      · obtain rfl : i = 0 := Fin.ext hi
        obtain rfl : p = 0 := hp.symm.trans (regDual_zero' _)
        exact hb
      · obtain rfl : i = Fin.last 1 := Fin.ext hi
        obtain rfl : p = Fin.last X.len := hp.symm.trans (regDual_last' _)
        exact ht
    · have h := openRel_sing (fs f) ((rel_iff f _ _).1 hab)
      have := congrArg (fun c : Open 1 => c.idx.val) h
      simp only [Open.reg_val, Open.sing_val] at this
      omega
  · exact (isTerminal_cone_sing hV m).hom_ext _ _

/-- The constant singular map into the apex. -/
def toApex (k : ℕ) : Fin k →o Fin 1 := ⟨fun _ => 0, fun _ _ _ => le_rfl⟩

lemma cone_reg_regDual (hV : IsTerminal V) (X : Ends s t) (i : Fin 2) :
    X.zig.reg (regDual (toApex X.zig.len) i) = (cone s t hV).zig.reg i := by
  have hi : i.val = 0 ∨ i.val = 1 := by omega
  rcases hi with hi | hi
  · obtain rfl : i = 0 := Fin.ext hi
    rw [regDual_zero', X.bot]
    exact (cone s t hV).bot.symm
  · obtain rfl : i = Fin.last 1 := Fin.ext hi
    rw [regDual_last', X.top]
    exact (cone s t hV).top.symm

/-- The HRV map of a fixed-boundary zigzag into the double cone. -/
noncomputable def toConeHRV (hV : IsTerminal V) (X : Ends s t) :
    HRVHom X.zig (cone s t hV).zig where
  fs := toApex X.zig.len
  sslice _ := (isTerminal_cone_sing hV _).from _
  rslice i := eqToHom (cone_reg_regDual hV X i)
  left _ _ := (isTerminal_cone_sing hV _).hom_ext _ _
  right _ _ := (isTerminal_cone_sing hV _).hom_ext _ _
  inner _ _ _ _ := (isTerminal_cone_sing hV _).hom_ext _ _
  empty _ _ := (isTerminal_cone_sing hV _).hom_ext _ _

/-- The cross label of an HRV map on a pair of regular elements is its regular slice. -/
lemma HRVHom.crossLabel_reg {X Y : Zig C} (H : HRVHom X Y) (i : Fin (Y.len + 1))
    {p : Fin (X.len + 1)} (hp : regDual H.fs i = p)
    (h : (bord H.toHom).rel (Open.reg p) (Open.reg i)) :
    (lab H.toHom).crossLabel h = eqToHom (congrArg X.reg hp.symm) ≫ H.rslice i := by
  subst hp
  rw [H.toHom_crossLabel h (Or.inr ⟨i, rfl, le_rfl, rfl⟩)]
  simp [HRVHom.candB]

/-- The map of a fixed-boundary zigzag into the double cone. -/
noncomputable def toCone (hV : IsTerminal V) (X : Ends s t) : X ⟶ cone s t hV :=
  ⟨(toConeHRV hV X).toHom,
    (HRVHom.crossLabel_reg _ 0 (regDual_zero' _) _).trans
      (eqToHom_trans (C := C) _ (cone_reg_regDual hV X 0)),
    (HRVHom.crossLabel_reg _ (Fin.last _) (regDual_last' _) _).trans
      (eqToHom_trans (C := C) _ (cone_reg_regDual hV X (Fin.last 1)))⟩

/-- **The double cone is terminal** among zigzags with fixed ends (Wei Constr 4.21; TT
`FixedBoundaryIntervals.isTerminal`). -/
noncomputable def isTerminalCone (s t : C) (hV : IsTerminal V) : IsTerminal (cone s t hV) :=
  IsTerminal.ofUniqueHom (toCone hV) fun X f => Ends.hom_ext <|
    hom_ext_cone hV ((f.2.1.trans (toCone hV X).2.1.symm)) (f.2.2.trans (toCone hV X).2.2.symm)

/-- **Recognition of the double cone** (TT `eq_cone_of_apex`): a zigzag with fixed ends, of
length one and with apex label `V`, is the double cone. -/
theorem eq_cone_of_apex (hV : IsTerminal V) (X : Ends s t) (hlen : X.zig.len = 1)
    (hl : ∀ j, X.zig.sing j = V) : X = cone s t hV := by
  obtain ⟨⟨k, L⟩, hb, ht⟩ := X
  dsimp only [reg, sing] at hlen hl hb ht
  subst hlen
  have hobj : ∀ c, L.obj c = coneObj s t V c := by
    intro c
    rcases Open.cases c with ⟨p, rfl⟩ | ⟨j, rfl⟩
    · have hp : p.val = 0 ∨ p.val = 1 := by omega
      rcases hp with hp | hp
      · obtain rfl : p = 0 := Fin.ext hp
        rw [hb]; simp [coneObj]
      · obtain rfl : p = Fin.last 1 := Fin.ext hp
        rw [ht]; simp [coneObj]
    · rw [hl j, coneObj_apex (by simp [Open.sing_val])]
  have hL : L = coneLabel s t hV := by
    refine CategoryTheory.Functor.ext hobj fun c d f => ?_
    by_cases hd : d.idx.val = 1
    · exact ((isTerminal_coneObj hV hd).ofIso (eqToIso (hobj d).symm)).hom_ext _ _
    · obtain rfl := Open.eq_of_le_of_ne_apex (leOfHom f) hd
      rw [Subsingleton.elim f (𝟙 c), L.map_id, (coneLabel s t hV).map_id, Category.id_comp]
      exact ((eqToHom_trans (C := C) _ _).trans (eqToHom_refl _ _)).symm
  subst hL
  rfl

end Cone

/-! ### Iterated boundary conditions -/

/-- **Iterated boundary conditions** (TT `RecursiveDoubleCone.Boundary`): starting from `Bool`,
each step is a pair of objects of the previous category, and moves to their fixed-boundary
category. -/
inductive Boundary : ℕ → Cat.{0, 0} → Type 1 where
  | point : Boundary 0 (Cat.of Bool)
  | step {n : ℕ} {C : Cat.{0, 0}} (B : Boundary n C) (s t : C) :
      Boundary (n + 1) (Cat.of (Ends s t))

namespace Boundary

/-- `true` is terminal in `Bool`. -/
def isTerminalTrue : IsTerminal (true : Bool) :=
  IsTerminal.ofUniqueHom (fun x : Bool => homOfLE (Bool.le_true x))
    (fun _ _ => Subsingleton.elim _ _)

/-- **The iterated double cone** (Wei Constr 4.21, classifier side; TT `terminalObject`): the
terminal object of each iterated fixed-boundary category. -/
noncomputable def terminal : {n : ℕ} → {C : Cat.{0, 0}} → Boundary n C → Σ V : C, IsTerminal V
  | _, _, .point => ⟨true, isTerminalTrue⟩
  | _, _, .step B s t => ⟨cone s t (terminal B).2, isTerminalCone s t (terminal B).2⟩

/-- The cells of an object of an iterated fixed-boundary category: a position at each level. -/
def Cell : {n : ℕ} → {C : Cat.{0, 0}} → Boundary n C → C → Type
  | _, _, .point, _ => PUnit
  | _, _, .step B _ _, X => Σ p : Open X.zig.len, Cell B (X.zig.label.obj p)

/-- Incidence of cells across a map: related positions, and recursively across the cross
label. -/
def Related : {n : ℕ} → {C : Cat.{0, 0}} → (B : Boundary n C) → {X Y : C} →
    (X ⟶ Y) → Cell B X → Cell B Y → Prop
  | _, _, .point, _, _, _, _, _ => True
  | _, _, .step B _ _, _, _, f, x, y =>
      ∃ h : (bord f.1).rel x.1 y.1, Related B ((lab f.1).crossLabel h) x.2 y.2

/-- The apex cell of the iterated double cone. -/
noncomputable def apex : {n : ℕ} → {C : Cat.{0, 0}} → (B : Boundary n C) → Cell B (terminal B).1
  | _, _, .point => PUnit.unit
  | _, _, .step B _ _ => ⟨Open.sing (0 : Fin 1), apex B⟩

/-- Every cell is incident to the apex across the map into the iterated double cone. -/
theorem related_apex : ∀ {n : ℕ} {C : Cat.{0, 0}} (B : Boundary n C) {X : C}
    (f : X ⟶ (terminal B).1) (x : Cell B X), Related B f x (apex B)
  | _, _, .point, _, _, _ => trivial
  | _, _, .step B _ _, _, f, x => by
    obtain ⟨y, hy⟩ := (bord f.1).isBordism.exists_rel_right x.1
    have hc := (bord f.1).isBordism.mono le_rfl (Open.le_apex y) hy
    exact ⟨hc, related_apex B _ x.2⟩

/-- The marking of a cell: the label of its last coordinate. -/
def Marked : {n : ℕ} → {C : Cat.{0, 0}} → (B : Boundary n C) → (X : C) → Cell B X → Prop
  | _, _, .point, b, _ => b = true
  | _, _, .step B _ _, X, x => Marked B (X.zig.label.obj x.1) x.2

/-- A cell of signature zero: singular at every level. -/
def ZeroSignature : {n : ℕ} → {C : Cat.{0, 0}} → (B : Boundary n C) → (X : C) → Cell B X → Prop
  | _, _, .point, _, _ => True
  | _, _, .step B _ _, X, x => x.1.idx.val % 2 = 1 ∧ ZeroSignature B (X.zig.label.obj x.1) x.2

theorem apex_marked_zero : ∀ {n : ℕ} {C : Cat.{0, 0}} (B : Boundary n C),
    Marked B (terminal B).1 (apex B) ∧ ZeroSignature B (terminal B).1 (apex B)
  | _, _, .point => ⟨rfl, trivial⟩
  | _, _, .step B _ _ => ⟨(apex_marked_zero B).1, rfl,
      (apex_marked_zero B).2⟩

/-- A top cell: every cell is incident to it across the identity. -/
def TopCell {n : ℕ} {C : Cat.{0, 0}} (B : Boundary n C) (X : C) (x : Cell B X) : Prop :=
  ∀ p : Cell B X, Related B (𝟙 X) p x

theorem apex_top {n : ℕ} {C : Cat.{0, 0}} (B : Boundary n C) :
    TopCell B (terminal B).1 (apex B) :=
  related_apex B (𝟙 _)

/-- Some cell of each object. -/
def someCell : {n : ℕ} → {C : Cat.{0, 0}} → (B : Boundary n C) → (X : C) → Cell B X
  | _, _, .point, _ => PUnit.unit
  | _, _, .step B _ _, _ => ⟨Open.reg 0, someCell B _⟩

/-- A singular position above every position of `Open k` forces `k = 1`. -/
lemma len_eq_one_of_top {k : ℕ} {v : Open k} (hv : ∀ c : Open k, c ≤ v)
    (hs : v.idx.val % 2 = 1) : k = 1 := by
  have h₀ := Open.le_iff.1 (hv (Open.reg 0))
  have h₁ := Open.le_iff.1 (hv (Open.reg (Fin.last k)))
  simp only [Open.reg_val, Fin.val_zero, Fin.val_last] at h₀ h₁
  have := v.idx.isLt
  omega

/-- **Recognition of the iterated double cone** (TT `eq_terminal_of_marked_zero_apex`): an
object with a marked top cell of signature zero is the iterated double cone. -/
theorem eq_terminal_of_marked_zero_apex : ∀ {n : ℕ} {C : Cat.{0, 0}} (B : Boundary n C)
    (X : C) (x : Cell B X), TopCell B X x → Marked B X x → ZeroSignature B X x →
    X = (terminal B).1
  | _, _, .point, _, _, _, hm, _ => hm
  | _, _, .step B s t, X, x, hx, hm, hz => by
    have hbase : ∀ c : Open X.zig.len, c ≤ x.1 := fun c => by
      obtain ⟨h, _⟩ := hx ⟨c, someCell B _⟩
      exact h
    have hfibre : TopCell B (X.zig.label.obj x.1) x.2 := by
      intro p
      obtain ⟨h, hp⟩ := hx ⟨x.1, p⟩
      have hi : (lab (𝟙 X.zig)).crossLabel h = 𝟙 _ :=
        (crossLabel_id h).trans (map_homOfLE_refl _ _ _)
      change Related B ((lab (𝟙 X.zig)).crossLabel h) p x.2 at hp
      rw [hi] at hp
      exact hp
    have hl := eq_terminal_of_marked_zero_apex B _ x.2 hfibre hm hz.2
    have hlen := len_eq_one_of_top hbase hz.1
    refine eq_cone_of_apex (terminal B).2 X hlen fun j => ?_
    have : x.1 = Open.sing j := by
      rw [Open.ext_iff', Open.sing_val]
      have := j.isLt
      have := x.1.idx.isLt
      have := hz.1
      omega
    show X.zig.label.obj (Open.sing j) = _
    rw [← this]
    exact hl

end Boundary

end Zig

end FCT.Truss
