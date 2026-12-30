module

public meta import Diagram.Widget.Edit
public import Diagram.Widget.Edit

/-!
# Server-owned snapshot tokens and coded refusals for the editor RPCs

PLAN §9.1 (`open` returns a server-owned snapshot token; no live metavariable escapes), §11.2
"Editor integrity" and §11.3 ("source changes underneath a gesture: refuse stale edits, request a
new view and preserve the original document").

**Tokens.**  Every view the server hands out for editing carries an opaque token:

* the editor scene (`rpcScene`, the `open` of PLAN §9.1) stores a `Snapshot` with the document
  URI and version, the marker range, whether the marker is a block step, and each goal's
  elaboration context, metavariable and fingerprint;
* the proof reader (`rpcProofSteps`) stores the URI, version and cursor position.

The client only ever sees the token string.  `rpcSuggest`, `rpcPrepareEdit` and
`rpcReplaceBlock` take the token instead of goals, marker and position, and run in the stored
context, so a request cannot pair a token with another goal.  A token is refused (`checkSnapshot`)
when it is unknown or expired, belongs to another document or kind of view (`select/stale`), or
was made for another document version (`edit/stale-version`).  The client then asks for a new view;
nothing is edited.  The store keeps at most `maxSnapshots` tokens, and storing a token for a
version drops the goals of the tokens of older versions of the same document (they are only
refused from then on).

The internal editor's view token (`Diagram.Widget.InternalEdit`) is created during elaboration,
which does not know the LSP version; it is bound instead to the source text up to the end of its
block (`SourceStamp`), and refused with `select/stale` once that text changes.

**Stale goals at `open`.**  The goals that the InfoView hands to the panel can come from an older
elaboration than the document the server now holds (the user typed in between).  `rpcScene`
reads the goals of the server's current elaboration at the marker itself, refuses with
`select/stale` when the panel's goals are not those (the same metavariables with the same
statements), and stores the server's own contexts under the token.

**Coded refusals.**  Every refusal is an `invalidParams` error with the message
`diagram [<code>]: <message>` (`docs/Conventions.md` §9).  A request whose payload does not decode
is refused with `decode/version` by the handler itself (`Payload`), instead of the RPC layer's
uncoded error.
-/

public meta section

namespace Diagram.Widget

open Lean Server Elab Meta

/-- A message in the coded form `diagram [code]: message`; a message that already starts with a
code keeps it. -/
def codedText (code msg : String) : String :=
  if msg.startsWith "diagram [" || msg.startsWith "action [" then msg
  else s!"diagram [{code}]: {msg}"

/-- Fail the request with a coded `invalidParams` error. -/
def reject {α} (code msg : String) : RequestM α :=
  throw <| .invalidParams (codedText code msg)

/-- The refusal of a protocol version other than `protocolVersion`, if it is one. -/
def protocolError? (p : Nat) : Option String :=
  if p == protocolVersion then none
  else some <| codedText "decode/version"
    s!"protocol version {p} is not supported (server speaks {protocolVersion}): reload the view"

def checkProtocol (p : Nat) : RequestM Unit := do
  if let some e := protocolError? p then throw <| .invalidParams e

/-! ## Payloads -/

/-- A request payload whose decoding failure reaches the handler, which refuses it with a code
(the RPC layer's own failure has none).  `json` is the payload as sent. -/
structure Payload (α : Type) where
  json : Json
  val : Except String α

instance {α} [RpcEncodable α] : RpcEncodable (Payload α) where
  rpcEncode p := match p.val with
    | .ok a => rpcEncode a
    | .error _ => pure p.json
  rpcDecode j := ExceptT.mk do
    let r ← (rpcDecode j : ExceptT String (ReaderT RpcObjectStore Id) α).run
    return .ok { json := j, val := r }

/-- The payload's value, or the coded refusal: `decode/version` for an unsupported `protocol`
field or a payload that does not decode as a request of `method`. -/
def Payload.decode {α} (p : Payload α) (method : String) : Except String α :=
  match p.json.getObjValAs? Nat "protocol" with
  | .ok v => if let some e := protocolError? v then .error e else body
  | .error _ => body
where
  body := match p.val with
    | .ok a => .ok a
    | .error e => .error <| codedText "decode/version"
        s!"malformed `{method}` request for protocol {protocolVersion}: {oneLine e 200}"

def Payload.get {α} (p : Payload α) (method : String) : RequestM α :=
  match p.decode method with
  | .ok a => pure a
  | .error e => throw <| .invalidParams e

/-! ## Snapshots -/

/-- What a token stands for. -/
structure Snapshot where
  /-- `editor` (an `rpcScene` view) or `reader` (an `rpcProofSteps` view). -/
  kind : String
  uri : String
  docVersion : Nat
  /-- The marker (`editor`), or the cursor as an empty range (`reader`). -/
  range : Lsp.Range
  /-- The marker is a step of a conventional block. -/
  block : Bool := false
  /-- The goals of the view, in their own elaboration contexts. -/
  goals : Array (ContextInfo × MVarId) := #[]
  fingerprints : Array String := #[]

/-- The tokens of this file worker, oldest first. -/
initialize snapshotStore : IO.Ref (Array (String × Snapshot)) ← IO.mkRef #[]

/-- Tokens handed out so far (part of each token). -/
initialize snapshotCounter : IO.Ref Nat ← IO.mkRef 0

/-- How many snapshots the store keeps. -/
def maxSnapshots : Nat := 64

/-- The store after adding `(token, s)`: the tokens of older versions of the same document lose
their goals (only the record of their version is kept, so that they are refused as
`edit/stale-version`), then the oldest beyond `maxSnapshots` are dropped. -/
def addSnapshot (store : Array (String × Snapshot)) (token : String) (s : Snapshot) :
    Array (String × Snapshot) :=
  let a := (store.map fun (k, t) =>
    if t.uri == s.uri && t.docVersion < s.docVersion then (k, { t with goals := #[] }) else (k, t)).push
    (token, s)
  if a.size > maxSnapshots then a.extract (a.size - maxSnapshots) a.size else a

def hexOf (b : ByteArray) : String :=
  b.foldl (init := "") fun s x =>
    let h := (Nat.toDigits 16 x.toNat)
    s ++ (if h.length < 2 then "0" else "") ++ String.ofList h

/-- Store a snapshot; returns its opaque token (random bytes and a counter, so tokens of a
restarted server never coincide with earlier ones). -/
def storeSnapshot (s : Snapshot) : IO String := do
  let n ← snapshotCounter.modifyGet fun n => (n + 1, n + 1)
  let token := s!"{hexOf (← IO.getRandomBytes 8)}.{n}"
  snapshotStore.modify (addSnapshot · token s)
  return token

def lookupSnapshot (token : String) : IO (Option Snapshot) := do
  return ((← snapshotStore.get).find? (·.1 == token)).map (·.2)

/-- Check a looked-up token against the request: the kind of view, the document and its current
version.  The error is the coded refusal. -/
def checkSnapshot (s? : Option Snapshot) (kind uri : String) (version : Nat) :
    Except String Snapshot := do
  let some s := s? | throw (codedText "select/stale"
    "this view is unknown to the server or has expired (for example after a restart): \
      request a new view; nothing was edited")
  unless s.kind == kind do throw (codedText "select/stale"
    s!"this token was handed out by the {s.kind}, not by the {kind}")
  unless s.uri == uri do throw (codedText "select/stale"
    s!"this view belongs to another document ({s.uri})")
  unless s.docVersion == version do throw (codedText "edit/stale-version"
    s!"the view was made for version {s.docVersion} of the document, which is now at version \
      {version}: request a new view; nothing was edited")
  return s

/-- Look up and check a token in the request's document. -/
def snapshotOf (token kind : String) : RequestM Snapshot := do
  let doc ← RequestM.readDoc
  match checkSnapshot (← lookupSnapshot token) kind doc.meta.uri doc.meta.version with
  | .ok s => return s
  | .error e => throw <| .invalidParams e

/-- Goal `k` of a snapshot (`select/out-of-range` if it has fewer). -/
def Snapshot.goal (s : Snapshot) (k : Nat) : Except String (ContextInfo × MVarId) :=
  match s.goals[k]? with
  | some g => .ok g
  | none => .error <| codedText "select/out-of-range"
      s!"no goal number {k}: the view has {s.goals.size} goal(s)"

/-! ## Read-only documents and cancelled requests -/

/-- Why the document `uri` cannot be edited, if it cannot: it is a file on disk that cannot be
opened for writing (read-only permissions, or a read-only file system).  The check opens the file
with `O_RDWR`, which neither creates nor truncates it, and closes it at once.  A document that is
not a `file:` URI, or whose file does not exist (yet), is taken as editable: the editor decides. -/
def readOnlyReason? (uri : String) : IO (Option String) := do
  let some path := System.Uri.fileUriToPath? uri | return none
  unless ← path.pathExists do return none
  if ← path.isDir then return none
  try
    let _h ← IO.FS.Handle.mk path .readWrite
    return none
  catch
    | .permissionDenied .. =>
      return some s!"the file `{path.fileName.getD path.toString}` is read-only"
    | e =>
      if ((toString e).toLower.splitOn "read-only file system").length > 1 then
        return some s!"the file `{path.fileName.getD path.toString}` is on a read-only file system"
      return none

/-- The refusal of an edit of a read-only document (`edit/out-of-range`: the document is not an
editable target). -/
def readOnlyText (reason : String) : String :=
  codedText "edit/out-of-range" s!"{reason}: edits are unavailable; nothing was edited"

/-- Refuse the request if its document is read-only. -/
def checkWritable (uri : String) : RequestM Unit := do
  if let some r ← readOnlyReason? uri then throw <| .invalidParams (readOnlyText r)

/-- The refusal of a request whose document was edited while it ran: its answer would describe
the previous version, so it is dropped (`limit/cancelled`, an inconclusive outcome). -/
def cancelledText (what : String) : String :=
  codedText "limit/cancelled" s!"the document was edited while {what} ran: its answer was \
    dropped; request a new view; nothing was edited"

/-- Refuse the request (`limit/cancelled`) if the document was edited since it was received. -/
def checkNotEdited (what : String) : RequestM Unit := do
  if ← (← readThe RequestContext).cancelTk.wasCancelledByEdit then
    throw <| .invalidParams (cancelledText what)

register_option diagram.test.holdUntilEdit : Bool := {
  defValue := false
  descr := "diagram (tests only): hold the editor's checks of moves and steps until the \
    document is edited (at most 30 s), so that their cancellation by an edit is deterministic"
}

/-- With `diagram.test.holdUntilEdit` set where the view's goals were elaborated, wait until the
request is cancelled by an edit (at most 30 s).  The protocol harness sets it in the document of
its cancellation check (`widget/test/protocol.mjs`, `cancel`): a check of a step takes a few
milliseconds, so without the hold the harness's edit can arrive after the answer, and the outcome
it checks depends on timing.  Off by default; no other document sets it. -/
def holdUntilEdit (snap : Snapshot) : RequestM Unit := do
  let some (ci, _) := snap.goals[0]? | return
  unless diagram.test.holdUntilEdit.get ci.options do return
  let tk := (← readThe RequestContext).cancelTk
  for _ in [0:3000] do
    if ← tk.wasCancelledByEdit then return
    IO.sleep 10

/-! ## Source stamps -/

/-- The source text up to a position, as a length and a hash (the internal editor's binding of a
view token to the text it was elaborated from). -/
structure SourceStamp where
  stop : String.Pos.Raw
  hash : UInt64
  deriving Inhabited

def SourceStamp.ofText (src : String) (stop : String.Pos.Raw) : SourceStamp :=
  { stop, hash := Hashable.hash (String.Pos.Raw.extract src 0 stop) }

/-- Does `src` still begin with the stamped text? -/
def SourceStamp.matches (s : SourceStamp) (src : String) : Bool :=
  s.stop ≤ src.rawEndPos && Hashable.hash (String.Pos.Raw.extract src 0 s.stop) == s.hash

end Diagram.Widget
