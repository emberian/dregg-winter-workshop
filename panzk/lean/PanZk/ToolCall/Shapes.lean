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
  ⟨9#64, 7#64, grant, [], notesAppend.digest,
    [(ascii "title", .shown (ascii "groceries")), (ascii "text", .committed (List.replicate 32 1))], 5, 999#64⟩

def refused : CallRecord := ⟨auth, .refused (.missingSlot (ascii "text"))⟩

/-- The grant waiting on verifier 11's caveat 12, and the token verifier 11 issued agent 9 for the
notes host, good until era 1000. -/
def caveated : AuthGrant := { grant with caveats := [⟨11#64, 12#64⟩] }
def token : DischargeToken := ⟨11#64, 12#64, 9#64, .bushel (Capability.hostBushel notesAppend.server), 13#64, 1000#64, none⟩
def discharged : CallAuth := { auth with grant := caveated, discharges := [token] }

def σ : Nat → Bytes := fun i => if i = 0 then ascii "a\"b" else ascii "line\nnext\u0001"

#guard hex notesAppend.digest == "2814bced0de50fe02cadf836777a951e9e224c8a16cdcb3d3f013e933b6bbb55"
#guard notesAppend.objectOf.bushelId.toNat == 18392347506161314862
#guard notesAppend.name.toNat == leNat notesAppend.digest
#guard hex auth.digest == "75a849f0dffbd3501d3236c7698d6b2738621bad43c010f103f3c4e96a596f43"
#guard hex refused.digest == "f6ceeb2d84fc97d1d1dbe5737519ebc79dfd0e01491e62a8ea9b2ee1a51e6b03"
#guard hex (Run.context (List.replicate 32 3) 2 (List.replicate 32 4) auth.digest) ==
  "2d50c6420c152327b600621384835e41c54cb06d7ea832b4d9f4c90fac3e872d"
-- A discharged caveat: the token's bytes (`DischargeToken::bytes`), the authorization's digest, and
-- the third-party clause without the token, with it twice, expired, or issued to another agent.
#guard hex (dischargeBytes token) ==
  "0b000000000000000c0000000000000009000000000000000d00000000000000e803000000000000012e6c492a9cbe3eff" ++
  "000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000"
#guard hex discharged.digest == "03db0c1832ee9b5bc80dbfd26d7959bb3d10c658637928c815fe78037af45077"
#guard (callClause notesAppend discharged).isNone
#guard (callClause notesAppend { discharged with discharges := [] }).map Clause.code == some 5
#guard (callClause notesAppend { discharged with discharges := [token, token] }).map Clause.code == some 5
#guard (callClause notesAppend { discharged with discharges := [{ token with expiryEra := 998#64 }] }).map Clause.code ==
  some 5
#guard (callClause notesAppend { discharged with discharges := [{ token with subject := 8#64 }] }).map Clause.code ==
  some 5
#guard hex (requestBytes notesAppend.method notesAppend.target notesAppend.server notesAppend.headers
    (fun _ => ascii "Bearer sk-test") (render σ notesAppend.body.skel)) ==
  "504f5354202f76312f6e6f74657320485454502f312e310d0a486f73743a206e6f7465732e6578616d706c652e746573740d0a617574686f72697a6174696f6e3a2042656172657220736b2d746573740d0a636f6e74656e742d747970653a206170706c69636174696f6e2f6a736f6e0d0a636f6e6e656374696f6e3a20636c6f73650d0a436f6e74656e742d4c656e6774683a2034320d0a0d0a7b227469746c65223a22615c2262222c2274657874223a226c696e655c6e6e6578745c7530303031227d"
-- The bytes `dregg_toolcall::shapes` loads each capability from.
#guard hex modelMessages.bytes ==
  "11000000000000006170692e616e7468726f7069632e636f6d0400000000000000504f53540c00000000000000" ++
  "2f76312f6d6573736167657304000000000000000900000000000000782d6170692d6b65790100000000000000" ++
  "001100000000000000616e7468726f7069632d76657273696f6e000a00000000000000323032332d30362d3031" ++
  "0c00000000000000636f6e74656e742d747970650010000000000000006170706c69636174696f6e2f6a736f6e" ++
  "0a00000000000000636f6e6e656374696f6e000500000000000000636c6f736517000000000000000009000000" ++
  "000000007b226d6f64656c223a00010000000000000022000f00000000000000636c617564652d6f7075732d34" ++
  "2d3500010000000000000022000e000000000000002c226d61785f746f6b656e73223a00040000000000000031" ++
  "303234000a000000000000002c2273797374656d223a0001000000000000002201000000000000000000010000" ++
  "000000000022000c000000000000002c226d65737361676573223a0001000000000000005b0008000000000000" ++
  "007b22726f6c65223a000100000000000000220004000000000000007573657200010000000000000022000b00" ++
  "0000000000002c22636f6e74656e74223a00010000000000000022010100000000000000000100000000000000" ++
  "220001000000000000007d0001000000000000005d0001000000000000007d0100000000000000000000000000" ++
  "00000220000000000000005a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a0100" ++
  "000000000000060000000000000070726f6d7074010000000000000000d007000000000000"
#guard hex gitIssueComment.bytes ==
  "0e000000000000006170692e6769746875622e636f6d0400000000000000504f535437000000000000002f7265" ++
  "706f732f656d62657269616e2f64726567672d77696e7465722d776f726b73686f702f6973737565732f312f63" ++
  "6f6d6d656e747305000000000000000d00000000000000617574686f72697a6174696f6e010000000000000000" ++
  "0600000000000000616363657074001b000000000000006170706c69636174696f6e2f766e642e676974687562" ++
  "2b6a736f6e0a00000000000000757365722d6167656e74000e0000000000000064726567672d746f6f6c63616c" ++
  "6c0c00000000000000636f6e74656e742d747970650010000000000000006170706c69636174696f6e2f6a736f" ++
  "6e0a00000000000000636f6e6e656374696f6e000500000000000000636c6f7365050000000000000000080000" ++
  "00000000007b22626f6479223a0001000000000000002201000000000000000000010000000000000022000100" ++
  "0000000000007d000000000000000001000000000000000700000000000000636f6d6d656e7400000000000000" ++
  "00000a00000000000000"
#guard hex gitIssuesQuery.bytes ==
  "0e000000000000006170692e6769746875622e636f6d0400000000000000504f535408000000000000002f6772" ++
  "617068716c04000000000000000d00000000000000617574686f72697a6174696f6e0100000000000000000a00" ++
  "000000000000757365722d6167656e74000e0000000000000064726567672d746f6f6c63616c6c0c0000000000" ++
  "0000636f6e74656e742d747970650010000000000000006170706c69636174696f6e2f6a736f6e0a0000000000" ++
  "0000636f6e6e656374696f6e000500000000000000636c6f73650f000000000000000009000000000000007b22" ++
  "7175657279223a00010000000000000022005f00000000000000717565727928246f3a537472696e67212c2472" ++
  "3a537472696e6721297b7265706f7369746f7279286f776e65723a246f2c6e616d653a2472297b697373756573" ++
  "286c6173743a35297b6e6f6465737b6e756d626572207469746c657d7d7d7d00010000000000000022000d0000" ++
  "00000000002c227661726961626c6573223a0005000000000000007b226f223a00010000000000000022010000" ++
  "000000000000000100000000000000220005000000000000002c2272223a000100000000000000220101000000" ++
  "00000000000100000000000000220001000000000000007d0001000000000000007d0000000000000000020000" ++
  "000000000005000000000000006f776e6572000000000000000004000000000000007265706f01000000000000" ++
  "00000100000000000000"
#guard hex mailSend.bytes ==
  "0e000000000000006170692e726573656e642e636f6d0400000000000000504f535407000000000000002f656d" ++
  "61696c7303000000000000000d00000000000000617574686f72697a6174696f6e0100000000000000000c0000" ++
  "0000000000636f6e74656e742d747970650010000000000000006170706c69636174696f6e2f6a736f6e0a0000" ++
  "0000000000636f6e6e656374696f6e000500000000000000636c6f736513000000000000000008000000000000" ++
  "007b2266726f6d223a000100000000000000220013000000000000006167656e744064726567672e6578616d70" ++
  "6c65000100000000000000220006000000000000002c22746f223a0001000000000000005b0001000000000000" ++
  "0022001400000000000000656d62657240656d6265722e736f6674776172650001000000000000002200010000" ++
  "00000000005d000b000000000000002c227375626a656374223a00010000000000000022010000000000000000" ++
  "000100000000000000220008000000000000002c2274657874223a000100000000000000220101000000000000" ++
  "00000100000000000000220001000000000000007d000000000000000002000000000000000700000000000000" ++
  "7375626a65637400000000000000000400000000000000746578740100000000000000003200000000000000"
#guard hex notesAppend.bytes ==
  "12000000000000006e6f7465732e6578616d706c652e746573740400000000000000504f535409000000000000" ++
  "002f76312f6e6f74657303000000000000000d00000000000000617574686f72697a6174696f6e010000000000" ++
  "0000000c00000000000000636f6e74656e742d747970650010000000000000006170706c69636174696f6e2f6a" ++
  "736f6e0a00000000000000636f6e6e656374696f6e000500000000000000636c6f736509000000000000000009" ++
  "000000000000007b227469746c65223a0001000000000000002201000000000000000000010000000000000022" ++
  "0008000000000000002c2274657874223a00010000000000000022010100000000000000000100000000000000" ++
  "220001000000000000007d0000000000000000020000000000000005000000000000007469746c650000000000" ++
  "0000000400000000000000746578740100000000000000000500000000000000"

#guard all.map (fun c => hex c.digest) ==
  ["cdefe5a0e804c0f5dc68a59217bcd411974ea6e8909ceb39f197ccd09b06f3b9",
   "33989ad668e4ef822f997ee0bb66ed063efccc166a4396a724e13e61afb6127c",
   "14322b17da4278c64a4f84cfd6aeb8aa1d8c6bcd8401a9726ad21c27b37275c7",
   "a1e878cceb7a4717200b9edcf72f18bebc90176d27671bc23cb8cc5c9cd139bc",
   "2814bced0de50fe02cadf836777a951e9e224c8a16cdcb3d3f013e933b6bbb55"]

end Kat

end PanZk.ToolCall.Shapes
