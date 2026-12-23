module

public import FCT.Truss.BundleOps
public import FCT.Geometry.TangleLinks
public import Mathlib.Order.KrullDimension

/-!
# Truss blocks, braces, embedding braces and face blocks

* **`STower.IsBlock`, `STower.IsMBlock`** (DD Def 2.225): a fibrewise closed tower whose total
  poset has an initial element, of depth `m` (`Order.coheight`).
* **`STower.IsBrace`, `STower.IsMBrace`** (DD Def 2.242): a fibrewise open tower whose total
  poset has a terminal element, of height `n - m` (`Order.height`; DD indexes braces by the height `k = n - m` of the terminal element).
* **`STower.isBrace_localBraceOver`** (DD Constr 2.243): the embedding brace of `x` in an open
  tower is the local brace `localBraceOver`, the tower of principal down-sets, with terminal
  element `x` of the same height as `x` (`height_localBraceOver_apex`).
* `STower.dual` (DD Def 2.206 on towers, levelwise `Bundle.dual`), exchanging fibrewise open
  and fibrewise closed (`isFibOpen_dual`, `isFibClosed_dual`).
* **`STower.faceBlock`, `STower.isMBlock_faceBlock`** (DD Constr 2.230): the face block of `x`
  in a closed tower, built across duality as the dual of the embedding brace of `x` in the dual
  tower.  Its total poset is the upper closure of `x` (`faceBlockTopIso`), and it is an
  `m`-block for `m` the depth of `x`.

DD builds face blocks first and transports them to braces; natively the local braces of
`FCT.Geometry.LocalBrace` come first.  For towers over the point these are DD's `n`-truss blocks
and braces.
-/

@[expose] public section

namespace FCT.Truss

open OrderDual

universe u

namespace OneTrussStr

variable {T : Type u} [PartialOrder T] (X : OneTrussStr T)

/-- The dual of a 1-truss is open exactly when the 1-truss is closed. -/
lemma isOpen_dual_iff : X.dual.IsOpen ↔ X.IsClosed :=
  ⟨fun h a ha => h (toDual a) ((X.dual_dim_eq_zero).2 ha),
    fun h a ha => h (ofDual a) ((X.dual_dim_eq_zero).1 ha)⟩

/-- The dual of a 1-truss is closed exactly when the 1-truss is open. -/
lemma isClosed_dual_iff : X.dual.IsClosed ↔ X.IsOpen :=
  ⟨fun h a ha => h (toDual a) ((X.dual_dim_eq_one).2 ha),
    fun h a ha => h (ofDual a) ((X.dual_dim_eq_one).1 ha)⟩

end OneTrussStr

namespace Bundle

variable {B : Type u} [PartialOrder B] {E : Type u} [PartialOrder E] (p : Bundle B E)

lemma dual_fibre_isOpen_iff (x : Bᵒᵈ) : (p.dual.fibre x).IsOpen ↔ (p.fibre (ofDual x)).IsClosed :=
  (OneTrussStr.isOpen_ofOrderIso _).trans (OneTrussStr.isOpen_dual_iff _)

lemma dual_fibre_isClosed_iff (x : Bᵒᵈ) :
    (p.dual.fibre x).IsClosed ↔ (p.fibre (ofDual x)).IsOpen :=
  (OneTrussStr.isClosed_ofOrderIso _).trans (OneTrussStr.isClosed_dual_iff _)

end Bundle

namespace STower

variable {B : PartOrd.{u}}

/-! ### Duals of towers -/

/-- **The dual tower**: dualise every bundle. -/
def dual : {n : ℕ} → {F : PartOrd.{u}} → STower B n F →
    STower (PartOrd.of Bᵒᵈ) n (PartOrd.of Fᵒᵈ)
  | _, _, base => base
  | _, _, snoc T p => snoc (dual T) p.dual

lemma proj_dual : {n : ℕ} → {F : PartOrd.{u}} → (T : STower B n F) → (x : F) →
    T.dual.proj (toDual x) = toDual (T.proj x)
  | _, _, base, _ => rfl
  | _, _, snoc T p, x => proj_dual T (p.proj x)

/-- The dual of a fibrewise closed tower is fibrewise open. -/
theorem isFibOpen_dual {n : ℕ} {F : PartOrd.{u}} (T : STower B n F) (hT : T.IsFibClosed) :
    T.dual.IsFibOpen := by
  induction T with
  | base => trivial
  | snoc T p ih => exact ⟨ih hT.1, fun x => (p.dual_fibre_isOpen_iff x).2 (hT.2 _)⟩

/-- The dual of a fibrewise open tower is fibrewise closed. -/
theorem isFibClosed_dual {n : ℕ} {F : PartOrd.{u}} (T : STower B n F) (hT : T.IsFibOpen) :
    T.dual.IsFibClosed := by
  induction T with
  | base => trivial
  | snoc T p ih => exact ⟨ih hT.1, fun x => (p.dual_fibre_isClosed_iff x).2 (hT.2 _)⟩

/-! ### Blocks and braces -/

/-- A **truss block** (DD Def 2.225): a fibrewise closed tower whose total poset has an initial
element. -/
def IsBlock {n : ℕ} {F : PartOrd.{u}} (T : STower B n F) : Prop :=
  T.IsFibClosed ∧ ∃ x : F, ∀ y, x ≤ y

/-- An **`m`-block** (DD Def 2.225): the initial element has depth `m`. -/
def IsMBlock {n : ℕ} {F : PartOrd.{u}} (T : STower B n F) (m : ℕ) : Prop :=
  T.IsFibClosed ∧ ∃ x : F, (∀ y, x ≤ y) ∧ Order.coheight x = m

/-- A **truss brace** (DD Def 2.242): a fibrewise open tower whose total poset has a terminal
element. -/
def IsBrace {n : ℕ} {F : PartOrd.{u}} (T : STower B n F) : Prop :=
  T.IsFibOpen ∧ ∃ x : F, ∀ y, y ≤ x

/-- An **`m`-brace**: the terminal element has height `n - m`, so it is an `(n - m)`-brace in the
indexing of DD Def 2.242. -/
def IsMBrace {n : ℕ} {F : PartOrd.{u}} (T : STower B n F) (m : ℕ) : Prop :=
  T.IsFibOpen ∧ ∃ x : F, (∀ y, y ≤ x) ∧ Order.height x = (n - m : ℕ)

lemma IsMBlock.isBlock {n : ℕ} {F : PartOrd.{u}} {T : STower B n F} {m : ℕ} (h : T.IsMBlock m) :
    T.IsBlock :=
  ⟨h.1, h.2.imp fun _ h => h.1⟩

lemma IsMBrace.isBrace {n : ℕ} {F : PartOrd.{u}} {T : STower B n F} {m : ℕ} (h : T.IsMBrace m) :
    T.IsBrace :=
  ⟨h.1, h.2.imp fun _ h => h.1⟩

/-! ### Embedding braces -/

/-- **Embedding braces** (DD Constr 2.243): in a fibrewise open tower, the local brace of `x`
(the tower of principal down-sets of its projections) is a brace with terminal element `x`. -/
theorem isBrace_localBraceOver {n : ℕ} {F : PartOrd.{u}} (T : STower B n F) (hT : T.IsFibOpen)
    (x : F) (b : B) (hb : T.proj x = b) : (T.localBraceOver x b hb).IsBrace :=
  ⟨isFibOpen_localBraceOver T hT x b hb, ⟨⟨x, le_rfl⟩, fun y => y.2⟩⟩

/-- The terminal element of the embedding brace has the height of `x`. -/
theorem height_localBraceOver_apex {F : PartOrd.{u}} (x : F) :
    Order.height (⟨x, le_rfl⟩ : Set.Iic x) = Order.height x := by
  have h₁ := Order.height_eq_krullDim_Iic x
  have h₂ : (Order.height (⊤ : Set.Iic x) : WithBot ℕ∞) = Order.krullDim (Set.Iic x) :=
    Order.height_top_eq_krullDim
  exact WithBot.coe_injective (h₂.trans h₁.symm)

/-- The embedding brace of `x` is an `m`-brace when `x` has height `n - m`. -/
theorem isMBrace_localBraceOver {n : ℕ} {F : PartOrd.{u}} (T : STower B n F) (hT : T.IsFibOpen)
    (x : F) (b : B) (hb : T.proj x = b) {m : ℕ} (hx : Order.height x = (n - m : ℕ)) :
    (T.localBraceOver x b hb).IsMBrace m :=
  ⟨isFibOpen_localBraceOver T hT x b hb, ⟨⟨x, le_rfl⟩, fun y => y.2,
    (height_localBraceOver_apex x).trans hx⟩⟩

/-! ### Face blocks -/

/-- **The face block** `T^{≥x}` (DD Constr 2.230), across duality: the dual of the embedding
brace of `x` in the dual tower. -/
def faceBlock {n : ℕ} {F : PartOrd.{u}} (T : STower B n F) (x : F) :=
  (T.dual.localBraceOver (toDual x) (toDual (T.proj x)) (T.proj_dual x)).dual

/-- The total poset of the face block is the upper closure of `x`. -/
def faceBlockTopIso {F : PartOrd.{u}} (x : F) :
    (Set.Iic (toDual x) : Set Fᵒᵈ)ᵒᵈ ≃o Set.Ici x where
  toFun y := ⟨ofDual (ofDual y).1, (ofDual y).2⟩
  invFun z := toDual ⟨toDual z.1, z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- The initial element of the face block, corresponding to `x`. -/
def faceBlockBot {F : PartOrd.{u}} (x : F) : (Set.Iic (toDual x) : Set Fᵒᵈ)ᵒᵈ :=
  toDual ⟨toDual x, le_rfl⟩

lemma faceBlockBot_le {F : PartOrd.{u}} (x : F) (y : (Set.Iic (toDual x) : Set Fᵒᵈ)ᵒᵈ) :
    faceBlockBot x ≤ y :=
  (ofDual y).2

/-- **Face blocks are blocks** (DD Constr 2.230). -/
theorem isBlock_faceBlock {n : ℕ} {F : PartOrd.{u}} (T : STower B n F) (hT : T.IsFibClosed)
    (x : F) : (T.faceBlock x).IsBlock :=
  ⟨isFibClosed_dual _ (isFibOpen_localBraceOver _ (isFibOpen_dual T hT) _ _ _),
    ⟨faceBlockBot x, faceBlockBot_le x⟩⟩

/-- The initial element of the face block has the depth of `x`. -/
theorem coheight_faceBlockBot {F : PartOrd.{u}} (x : F) :
    Order.coheight (faceBlockBot x) = Order.coheight x := by
  rw [← Order.coheight_orderIso (faceBlockTopIso x)]
  have h₁ := Order.coheight_eq_krullDim_Ici x
  have h₂ : (Order.coheight (⊥ : Set.Ici x) : WithBot ℕ∞) = Order.krullDim (Set.Ici x) :=
    Order.coheight_bot_eq_krullDim
  exact WithBot.coe_injective (h₂.trans h₁.symm)

/-- **The face block of `x` is an `m`-block for `m` the depth of `x`** (DD Constr 2.230). -/
theorem isMBlock_faceBlock {n : ℕ} {F : PartOrd.{u}} (T : STower B n F) (hT : T.IsFibClosed)
    (x : F) {m : ℕ} (hx : Order.coheight x = m) : (T.faceBlock x).IsMBlock m :=
  ⟨(isBlock_faceBlock T hT x).1, ⟨faceBlockBot x, faceBlockBot_le x,
    (coheight_faceBlockBot x).trans hx⟩⟩

end STower

end FCT.Truss
