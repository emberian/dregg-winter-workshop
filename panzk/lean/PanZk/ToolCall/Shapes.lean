import PanZk.ToolCall.Statement

/-! # `PanZk.ToolCall.Shapes` — capabilities over real web2 services, as values

Each value is a `Capability`: what the request is (method, target, headers with the credential
header's value a `credential` hole the broker fills, the body's skeleton), which holes the
capability fixes itself and which the caller fills by name, how the response is read, and what a
call costs. A grant over one of them is an Authmesh grant on `cap.objectOf`: scoped to the host's
bushel it covers every capability of that host, scoped to the object only that call shape.

What a certificate of a call shows is the instance's view: the template's literal bytes, the
shown slot values, the commitments of committed ones; never the credential (its header value is a
hole whose bytes no view names) and never a hidden slot's value.

* `modelMessages`: a hosted model's messages API. The system prompt is the capability's own hole,
  committed; the user's prompt is the caller's slot. One model, one `max_tokens`, no tools: the
  skeleton has no member a filled value could add (`established_body`).
* `gitIssueComment`: a comment on one issue of one repository of a git host. Owner, repository and
  issue are in the request target, so a grant on this object writes to that issue and nowhere
  else; the caller fills the comment's text.
* `gitIssuesQuery`: reading a repository's latest issues through the git host's GraphQL endpoint
  (a `POST` whose query is a literal and whose variables are the caller's slots). Granting this
  object and not `gitIssueComment` is read access without write access on the same host.
* `mailSend`: sending mail from one fixed sender to one fixed recipient; the caller fills subject
  and text.
* `notesAppend`: the stand-in service the end-to-end test calls (`keygate`'s tool-call test,
  pqtlsn's offline TLS server answering for `notes.example.test`): append a note, the caller fills
  its title and text. -/

namespace PanZk.ToolCall.Shapes

open PanZk.WitnessedCall PanZk.ToolCall

set_option autoImplicit false

/-- A JSON string value with one hole. -/
def hole (i : Nat) : TVal := .str [.hole i]

/-- A JSON string literal. -/
def lit (s : String) : TVal := .str [.lit (ascii s)]

/-- A JSON object from members. -/
def obj : List (String × TVal) → TVal
  | ms => .obj (ms.foldr (fun (k, v) acc => .cons (ascii k) v acc) .nil)

/-- A JSON array from elements. -/
def arr : List TVal → TVal
  | xs => .arr (xs.foldr .cons .nil)

def json : Bytes × HeaderValue := (ascii "content-type", .shown (ascii "application/json"))

/-- The notary reads a response until the server closes, so a request ends its connection
(pqtlsn's request grammar asks the last request of a session for exactly one). -/
def close : Bytes × HeaderValue := (ascii "connection", .shown (ascii "close"))

/-- The system prompt every call of `modelMessages` carries, as its commitment (a placeholder
value here; a deployment pins the commitment of its own prompt). -/
def systemCommit : Bytes := List.replicate 32 0x5a

def modelMessages : Capability where
  server := ascii "api.anthropic.com"
  method := ascii "POST"
  target := ascii "/v1/messages"
  headers := [(ascii "x-api-key", .credential 0), (ascii "anthropic-version", .shown (ascii "2023-06-01")), json, close]
  body := obj [("model", lit "claude-opus-4-5"), ("max_tokens", .num (ascii "1024")),
    ("system", hole 0), ("messages", arr [obj [("role", lit "user"), ("content", hole 1)]])]
  pinned := [(0, .committed systemCommit)]
  slots := [(ascii "prompt", 1)]
  form := .json
  price := 2000

def gitIssueComment : Capability where
  server := ascii "api.github.com"
  method := ascii "POST"
  target := ascii "/repos/emberian/dregg-winter-workshop/issues/1/comments"
  headers := [(ascii "authorization", .credential 0), (ascii "accept", .shown (ascii "application/vnd.github+json")),
    (ascii "user-agent", .shown (ascii "dregg-toolcall")), json, close]
  body := obj [("body", hole 0)]
  pinned := []
  slots := [(ascii "comment", 0)]
  form := .json
  price := 10

def gitIssuesQuery : Capability where
  server := ascii "api.github.com"
  method := ascii "POST"
  target := ascii "/graphql"
  headers := [(ascii "authorization", .credential 0), (ascii "user-agent", .shown (ascii "dregg-toolcall")), json, close]
  body := obj [("query", lit "query($o:String!,$r:String!){repository(owner:$o,name:$r){issues(last:5){nodes{number title}}}}"),
    ("variables", obj [("o", hole 0), ("r", hole 1)])]
  pinned := []
  slots := [(ascii "owner", 0), (ascii "repo", 1)]
  form := .json
  price := 1

def mailSend : Capability where
  server := ascii "api.resend.com"
  method := ascii "POST"
  target := ascii "/emails"
  headers := [(ascii "authorization", .credential 0), json, close]
  body := obj [("from", lit "agent@dregg.example"), ("to", arr [lit "ember@ember.software"]),
    ("subject", hole 0), ("text", hole 1)]
  pinned := []
  slots := [(ascii "subject", 0), (ascii "text", 1)]
  form := .json
  price := 50

def notesAppend : Capability where
  server := ascii "notes.example.test"
  method := ascii "POST"
  target := ascii "/v1/notes"
  headers := [(ascii "authorization", .credential 0), json, close]
  body := obj [("title", hole 0), ("text", hole 1)]
  pinned := []
  slots := [(ascii "title", 0), (ascii "text", 1)]
  form := .json
  price := 5

def all : List Capability := [modelMessages, gitIssueComment, gitIssuesQuery, mailSend, notesAppend]

-- Every capability here is well formed (`Capability.WellFormed`, evaluated) and is a `POST`.

#guard all.all (fun c => decide (c.slots.map Prod.fst).Nodup && decide (c.slots.map Prod.snd).Nodup &&
  c.slots.all (fun s => (c.pinned.lookup s.2).isNone))
#guard all.all (fun c => c.op == some 2)

-- The two capabilities of the git host share its bushel; the mail API's is another.
#guard Capability.hostBushel gitIssueComment.server == Capability.hostBushel gitIssuesQuery.server
#guard Capability.hostBushel gitIssueComment.server != Capability.hostBushel mailSend.server
#guard gitIssueComment.objectOf != gitIssuesQuery.objectOf

/-! ## Known answers

`dregg-toolcall`'s tests (`identity/crates/dregg-toolcall/src/tests.rs`) check the same values,
so the Rust reads and writes these bytes as these definitions do. -/

namespace Kat

open PanZk.Bushel

/-- Lowercase hexadecimal. -/
def hex (b : Bytes) : String :=
  String.join (b.map fun x => (if x < 16 then "0" else "") ++ String.ofList (Nat.toDigits 16 x))

def grant : AuthGrant :=
  ⟨7#64, 9#64, .bushel (Capability.hostBushel notesAppend.server), 4#64, 100#64, 50#64, 1000#64, []⟩

def auth : CallAuth :=
  ⟨9#64, 7#64, grant, notesAppend.digest,
    [(ascii "title", .shown (ascii "groceries")), (ascii "text", .committed (List.replicate 32 1))], 5, 999#64⟩

def refused : CallRecord := ⟨auth, .refused (.missingSlot (ascii "text"))⟩

def σ : Nat → Bytes := fun i => if i = 0 then ascii "a\"b" else ascii "line\nnext\u0001"

#guard hex notesAppend.digest == "2814bced0de50fe02cadf836777a951e9e224c8a16cdcb3d3f013e933b6bbb55"
#guard notesAppend.objectOf.bushelId.toNat == 18392347506161314862
#guard notesAppend.objectOf.instanceId.toNat == 16145375037132379176
#guard hex auth.digest == "b1942476413d88849ae9820cb737c07d64accb57b30513c06a5bc5c7bcebe2d2"
#guard hex refused.digest == "e38748468b22d75aafd7e63043cdb52c133ebd57c17609e34acd3da07e8d0e41"
#guard hex (Run.context (List.replicate 32 3) 2 (List.replicate 32 4) auth.digest) ==
  "a146adfdc5a42dabc46f630fe237ca46570d90eeaf1461f65831239842e6d296"
#guard hex (requestBytes notesAppend.method notesAppend.target notesAppend.server notesAppend.headers
    (fun _ => ascii "Bearer sk-test") (render σ notesAppend.body.skel)) ==
  "504f5354202f76312f6e6f74657320485454502f312e310d0a486f73743a206e6f7465732e6578616d706c652e746573740d0a617574686f72697a6174696f6e3a2042656172657220736b2d746573740d0a636f6e74656e742d747970653a206170706c69636174696f6e2f6a736f6e0d0a636f6e6e656374696f6e3a20636c6f73650d0a436f6e74656e742d4c656e6774683a2034320d0a0d0a7b227469746c65223a22615c2262222c2274657874223a226c696e655c6e6e6578745c7530303031227d"
#guard all.map (fun c => hex c.digest) ==
  ["cdefe5a0e804c0f5dc68a59217bcd411974ea6e8909ceb39f197ccd09b06f3b9",
   "33989ad668e4ef822f997ee0bb66ed063efccc166a4396a724e13e61afb6127c",
   "14322b17da4278c64a4f84cfd6aeb8aa1d8c6bcd8401a9726ad21c27b37275c7",
   "a1e878cceb7a4717200b9edcf72f18bebc90176d27671bc23cb8cc5c9cd139bc",
   "2814bced0de50fe02cadf836777a951e9e224c8a16cdcb3d3f013e933b6bbb55"]

end Kat

end PanZk.ToolCall.Shapes
