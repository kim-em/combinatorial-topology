import Diagram.Widget
import Mathlib.CategoryTheory.Monoidal.Hopf_

/-!
# Diagram editor: headless tests of snapshot tokens and coded refusals

The pure parts of `Diagram.Widget.Snapshot` that the RPC methods use (PLAN §11.2 "Editor
integrity"): the token store and its invalidation, the checks of a token against the request's
document, the coded refusal of a malformed payload, the internal editor's source stamp, and the
line that edits a goal other than the main one.  The same refusals through a real server are in
`widget/test/protocol.mjs` (parts `integrity` and `multi`).
-/

open Lean Server Diagram.Widget

namespace Diagram.Tests.Widget.Snapshot

/-- The code of a refusal (`diagram [code]: …`). -/
def codeOf (e : String) : String := ((codedMessage? e).map (·.1)).getD "uncoded"

def errCode {α} : Except String α → String
  | .error e => codeOf e
  | .ok _ => "ok"

/-! ## Coded messages -/

#guard codedText "select/stale" "gone" == "diagram [select/stale]: gone"
-- a message that already carries a code keeps it
#guard codedText "select/no-match" "diagram [rule/unlicensed]: needs a symmetry" ==
  "diagram [rule/unlicensed]: needs a symmetry"
#guard codeOf (codedText "edit/stale-version" "moved") == "edit/stale-version"
#guard protocolError? protocolVersion == none
#guard (protocolError? 2).map codeOf == some "decode/version"

/-! ## Payloads -/

/-- Decode `j` as the payload of an `rpcSuggest` request (no RPC references involved). -/
def suggestPayload (j : Json) : Except String SuggestParams :=
  match (rpcDecode j : ExceptT String (ReaderT RpcObjectStore Id) (Payload SuggestParams)).run {} with
  | .ok p => p.decode "rpcSuggest"
  | .error e => .error s!"the payload itself failed: {e}"

def goodSuggest : Json :=
  Json.mkObj [("protocol", protocolVersion), ("snapshot", "t.1"), ("goalIndex", 0),
    ("selection", Json.mkObj [("side", "lhs"), ("layers", Json.arr #[1, 2])])]

#guard match suggestPayload goodSuggest with
  | .ok p => p.snapshot == "t.1" && p.selection.layers == #[1, 2]
  | .error _ => false
-- missing fields, wrong types, a number instead of an object: refused with a code, by the handler
#guard errCode (suggestPayload (Json.mkObj [("protocol", protocolVersion)])) == "decode/version"
#guard errCode (suggestPayload (goodSuggest.setObjVal! "selection" "lhs")) == "decode/version"
#guard errCode (suggestPayload (goodSuggest.setObjVal! "goalIndex" (-1 : Int))) == "decode/version"
#guard errCode (suggestPayload (42 : Nat)) == "decode/version"
-- an old protocol is named as such, even when its fields do not decode
#guard match suggestPayload ((Json.mkObj [("protocol", 2), ("goals", Json.arr #[])])) with
  | .error e => codeOf e == "decode/version" && (e.splitOn "protocol version 2").length > 1
  | .ok _ => false

/-! ## Tokens -/

def snap (uri : String) (v : Nat) (kind := "editor") : Snapshot :=
  { kind, uri, docVersion := v, range := ⟨⟨3, 2⟩, ⟨3, 10⟩⟩, fingerprints := #["fp"] }

#guard errCode (checkSnapshot none "editor" "file:///a.lean" 1) == "select/stale"
#guard errCode (checkSnapshot (snap "file:///a.lean" 1) "editor" "file:///a.lean" 1) == "ok"
#guard errCode (checkSnapshot (snap "file:///a.lean" 1) "editor" "file:///a.lean" 2) ==
  "edit/stale-version"
#guard errCode (checkSnapshot (snap "file:///a.lean" 1) "editor" "file:///b.lean" 1) ==
  "select/stale"
#guard errCode (checkSnapshot (snap "file:///a.lean" 1 "reader") "editor" "file:///a.lean" 1) ==
  "select/stale"
#guard errCode ((snap "file:///a.lean" 1).goal 0) == "select/out-of-range"

-- a newer version keeps the records of older tokens (so they are refused as stale versions), and
-- other documents' tokens untouched; the store is bounded
#guard
  let st := addSnapshot (addSnapshot #[] "a" (snap "u" 1)) "b" (snap "w" 1)
  let st := addSnapshot st "c" (snap "u" 2)
  st.map (·.1) == #["a", "b", "c"] &&
    errCode (checkSnapshot ((st.find? (·.1 == "a")).map (·.2)) "editor" "u" 2) == "edit/stale-version" &&
    errCode (checkSnapshot ((st.find? (·.1 == "b")).map (·.2)) "editor" "w" 1) == "ok"
#guard
  let st := (List.range (maxSnapshots + 5)).foldl (init := #[])
    fun st k => addSnapshot st s!"t{k}" (snap "u" 1)
  st.size == maxSnapshots && st[0]?.map (·.1) == some "t5"

-- tokens are opaque and distinct, and look up their snapshot
#eval show IO Unit from do
  let t₁ ← storeSnapshot (snap "file:///x.lean" 7)
  let t₂ ← storeSnapshot (snap "file:///x.lean" 7)
  unless t₁ != t₂ do throw <| IO.userError "two views share a token"
  unless !(t₁.splitOn "x.lean").length > 1 do throw <| IO.userError "the token names the document"
  let some s ← lookupSnapshot t₂ | throw <| IO.userError "the token is not stored"
  unless s.docVersion == 7 do throw <| IO.userError "wrong snapshot"
  if (← lookupSnapshot "nonsense").isSome then throw <| IO.userError "an unknown token resolves"

/-! ## Source stamps (the internal editor's view tokens) -/

def src₀ : String := "theorem t : x := by\n  diagram? internal using P\n    start a\n-- tail\n"

/-- The stamp of `src₀` up to the end of its block. -/
def stamp₀ : SourceStamp := .ofText src₀ ⟨(src₀.splitOn "-- tail")[0]!.utf8ByteSize⟩

#guard stamp₀.matches src₀
#guard stamp₀.matches (src₀ ++ "-- an edit after the block\n")
#guard !stamp₀.matches ("-- an edit above\n" ++ src₀)
#guard !stamp₀.matches (src₀.replace "start a" "start b")
#guard !stamp₀.matches "theorem t"

/-! ## Several goals -/

#guard lineForGoal 0 "diagram_close" == "diagram_close"
#guard lineForGoal 1 "diagram_rw lhs [r]" == "on_goal 2 => diagram_rw lhs [r]"

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj

variable {C : Type} [Category C] [MonoidalCategory C] [BraidedCategory C]

/-- The line the editor writes for a move on the second goal of `widget/test/fixtures/Multi.lean`
acts on that goal only: the first goal is then closed by the R3 steps, and the second by
`diagram_close`. -/
example {A B : C} [HopfObj A] [HopfObj B] (f : A ⟶ B) [IsBimonHom f] :
    (Δ ≫ (f ≫ 𝒮) ▷ A ≫ B ◁ f ≫ μ = ε ≫ η) ∧ (f ≫ Δ = Δ ≫ (f ⊗ₘ f)) := by
  refine ⟨?_, ?_⟩
  on_goal 2 => diagram_rw lhs [IsComonHom.hom_comul f]
  diagram_exchange lhs at 3
  diagram_rw lhs [← IsComonHom.hom_comul f] at 1 3
  diagram_rw lhs [HopfObj.antipode_left B] at 2 4
  diagram_rw lhs [IsComonHom.hom_counit f] at 1 2
  diagram_close
  diagram_close

end Diagram.Tests.Widget.Snapshot
