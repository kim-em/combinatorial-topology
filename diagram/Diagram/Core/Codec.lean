module

public import Diagram.Core.Code

/-!
# Diagram.Core.Codec — untyped wire trees

External data arrives as an untyped `Tree` (naturals and lists).  Every code type
has a total erasure `enc` and a partial decoder `dec`; a `Codec` bundles them with
the round trip `dec (enc a) = some a`.  Decoders recurse on the *dimension* and on
lists, never on the tree itself, so they are structural and bounded by the
dimension supplied by the caller.  Decoding checks only shape; validity is
`Diagram.Core.Check`.
-/

@[expose] public section

namespace Diagram.Core

/-- Untyped wire tree. -/
inductive Tree where
  | leaf (n : Nat)
  | node (ts : List Tree)
  deriving Repr, Inhabited

/-- Encoder, partial decoder and round trip. -/
structure Codec (α : Type) where
  enc : α → Tree
  dec : Tree → Option α
  dec_enc : ∀ a, dec (enc a) = some a

namespace Codec

/-- Decode a list elementwise. -/
def decList {α : Type} (dec : Tree → Option α) : List Tree → Option (List α)
  | [] => some []
  | t :: ts => match dec t, decList dec ts with
    | some a, some as => some (a :: as)
    | _, _ => none

theorem decList_map {α : Type} (c : Codec α) (l : List α) : decList c.dec (l.map c.enc) = some l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [decList, c.dec_enc, ih]

def nat : Codec Nat where
  enc n := .leaf n
  dec | .leaf n => some n | _ => none
  dec_enc _ := rfl

def list {α : Type} (c : Codec α) : Codec (List α) where
  enc l := .node (l.map c.enc)
  dec | .node ts => decList c.dec ts | _ => none
  dec_enc l := decList_map c l

def option {α : Type} (c : Codec α) : Codec (Option α) where
  enc | none => .node [] | some a => .node [c.enc a]
  dec | .node [] => some none | .node [t] => (c.dec t).map some | _ => none
  dec_enc a := by cases a <;> simp [c.dec_enc]

/-- Pairs. -/
def prod {α β : Type} (ca : Codec α) (cb : Codec β) : Codec (α × β) where
  enc p := .node [ca.enc p.1, cb.enc p.2]
  dec t := match t with
    | .node [a, b] => (match ca.dec a, cb.dec b with
      | some a, some b => some (a, b)
      | _, _ => none)
    | _ => none
  dec_enc p := by simp [ca.dec_enc, cb.dec_enc]

/-- Transport along an encoding into a type with a codec. -/
def map {α β : Type} (c : Codec α) (f : β → α) (g : α → Option β) (h : ∀ b, g (f b) = some b) :
    Codec β where
  enc b := c.enc (f b)
  dec t := (c.dec t).bind g
  dec_enc b := by simp [c.dec_enc, h]

def height : Codec Height :=
  nat.map Height.toNat (fun n => some (Height.ofNat n)) (fun h => by simp [Height.ofNat_toNat])

def gen : Codec Gen :=
  (prod nat nat).map (fun g => (g.id, g.dim)) (fun p => some ⟨p.1, p.2⟩) (fun _ => rfl)

def orientation : Codec Orientation :=
  nat.map (fun | .neg => 0 | .zero => 1 | .pos => 2)
    (fun | 0 => some .neg | 1 => some .zero | 2 => some .pos | _ => none)
    (fun o => by cases o <;> rfl)

def boundaryPath : Codec BoundaryPath :=
  (prod nat nat).map (fun b => (match b.boundary with | .source => 0 | .target => 1, b.depth))
    (fun | (0, d) => some ⟨.source, d⟩ | (1, d) => some ⟨.target, d⟩ | _ => none)
    (fun b => by rcases b with ⟨_ | _, d⟩ <;> rfl)

def frameLabel : Codec FrameLabel :=
  (prod boundaryPath (list (list height))).map (fun l => (l.path, l.coords))
    (fun p => some ⟨p.1, p.2⟩) (fun _ => rfl)

def cell0 : Codec Cell0 :=
  (prod gen orientation).map (fun c => (c.gen, c.ori)) (fun p => some ⟨p.1, p.2⟩) (fun _ => rfl)

def rew0 : Codec Rew0 :=
  (option (prod (prod cell0 cell0) (option frameLabel))).map
    (fun | .id => none | .step a b l => some ((a, b), l))
    (fun | none => some .id | some ((a, b), l) => some (.step a b l))
    (fun r => by cases r <;> rfl)

def cospan {R : Type} (c : Codec R) : Codec (Cospan R) :=
  (prod c c).map (fun s => (s.fwd, s.bwd)) (fun p => some ⟨p.1, p.2⟩) (fun _ => rfl)

def coneBody {R : Type} (c : Codec R) : Codec (ConeBody R) :=
  (prod (prod (list (cospan c)) (cospan c)) (prod (list c) (list c))).map
    (fun b => ((b.source, b.target), (b.reg, b.sing)))
    (fun p => some ⟨p.1.1, p.1.2, p.2.1, p.2.2⟩) (fun _ => rfl)

def cone {R : Type} (c : Codec R) : Codec (Cone R) :=
  (prod nat (coneBody c)).map (fun k => (k.index, k.body)) (fun p => some ⟨p.1, p.2⟩) (fun _ => rfl)

def diagN {D R : Type} (cd : Codec D) (cr : Codec R) : Codec (DiagN D R) :=
  (prod cd (list (cospan cr))).map (fun d => (d.source, d.cospans)) (fun p => some ⟨p.1, p.2⟩)
    (fun _ => rfl)

/-- Codec for `n`-rewrites. -/
def rew : (n : Nat) → Codec (Rew n)
  | 0 => rew0
  | n + 1 => list (cone (rew n))

/-- Codec for `n`-diagrams. -/
def diag : (n : Nat) → Codec (Diag n)
  | 0 => cell0
  | n + 1 => diagN (diag n) (rew n)

end Codec

/-- Erase an `n`-diagram to a wire tree. -/
def Diag.toTree {n : Nat} (d : Diag n) : Tree := (Codec.diag n).enc d

/-- Decode a wire tree as an `n`-diagram (shape only; validity is `Diag.check`). -/
def Diag.ofTree? (n : Nat) (t : Tree) : Option (Diag n) := (Codec.diag n).dec t

theorem Diag.ofTree?_toTree {n : Nat} (d : Diag n) : Diag.ofTree? n d.toTree = some d :=
  (Codec.diag n).dec_enc d

end Diagram.Core
