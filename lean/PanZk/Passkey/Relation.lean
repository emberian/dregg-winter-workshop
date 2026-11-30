import PanZk.Passkey.Json
import PanZk.Passkey.Cose
import Dsig.Emit.P256.Spec

/-! # WebAuthn assertion verification: the relation

What the passkey proof proves, stated against the W3C Web Authentication Level 3
Recommendation (§7.2, "Verifying an Authentication Assertion", and the client-data serialization
of §5.8.1.1). A relying party (RP) knows the statement; the prover knows an assertion.

**Public** (`Statement`): the RP ID, the challenge the RP issued, the expected origin, the
signature counter the RP stored for the credential, whether the RP requires user verification,
and a commitment to the credential public key.

**Secret** (`Assertion`): the authenticator data, the clientDataJSON, the credential public key
(a COSE_Key), the commitment's blinding bytes, and the signature. So an accepted proof says "an
assertion for this challenge and origin, signed by the key behind this commitment, passes the
RP's checks", and nothing more about which key.

The checks of §7.2 that the relation keeps, in the Recommendation's order:

* the client data is a JSON object whose `type` is `"webauthn.get"`, whose `challenge` is the
  base64url encoding of the RP's challenge and whose `origin` is the expected origin; `crossOrigin`
  is `false` and there is no `topOrigin` (an RP that accepts no cross-origin assertions);
* the authenticator data is at least 37 bytes, has no attested credential data (AT clear), and
  has ED set exactly when it is longer than 37 bytes (§6.1);
* the `rpIdHash` of the authenticator data is SHA-256 of the RP ID;
* the UP flag is set; the UV flag is set if the RP requires it; BS is set only if BE is;
* the signature verifies, by FIPS 186-5 ECDSA on P-256, over `authData ‖ SHA-256(clientDataJSON)`
  under the credential public key;
* the signature counter: if it or the stored counter is nonzero, it is greater than the stored
  counter. §7.2 leaves a counter that did not grow to the RP's risk policy; this relation takes
  the strict policy and rejects it.

**Client data, two readings at once.** §7.2 has the RP run a JSON parser; §5.8.1.2 lets an RP
instead check a byte prefix ("limited verification"). The two disagree on texts no conforming
client produces: `{"type":"webauthn.get","challenge":C,"origin":O,"crossOrigin":false,
"origin":E}` passes limited verification for `O`, while an ECMAScript `JSON.parse` reads origin
`E`. `ClientDataOk` asks for both: the limited prefix, and a JSON parse (`Json.parse`) in which
each member the RP reads occurs exactly once with the expected value. An RP of either kind is
then bound by the proof.

**Not in the relation.** Credential lookup by ID and user handle (§7.2 steps on
`allowCredentials` and `userHandle`), extension outputs, backup-state policy beyond the BE/BS
consistency check, and keys other than ES256. An `Assertion` with a key commitment replaces the
lookup: the RP stores the commitment at registration. -/

namespace PanZk.Passkey

open Dsig.Emit.P256 (ecdsaP256Verify)

set_option autoImplicit false

/-! ## Client data -/

/-- The UTF-8 encoding of a scalar value (RFC 3629 §3). -/
def utf8Encode (c : Nat) : List UInt8 :=
  if c < 0x80 then [UInt8.ofNat c]
  else if c < 0x800 then [UInt8.ofNat (0xC0 + c / 64), UInt8.ofNat (0x80 + c % 64)]
  else if c < 0x10000 then
    [UInt8.ofNat (0xE0 + c / 4096), UInt8.ofNat (0x80 + c / 64 % 64), UInt8.ofNat (0x80 + c % 64)]
  else
    [UInt8.ofNat (0xF0 + c / 262144), UInt8.ofNat (0x80 + c / 4096 % 64),
      UInt8.ofNat (0x80 + c / 64 % 64), UInt8.ofNat (0x80 + c % 64)]

def hexLower (v : Nat) : UInt8 := if v < 10 then UInt8.ofNat (0x30 + v) else UInt8.ofNat (0x61 + v - 10)

/-- One code point of `CCDToString`, §5.8.1.1. -/
def ccdChar (c : Nat) : List UInt8 :=
  if c = 0x22 then [0x5C, 0x22]
  else if c = 0x5C then [0x5C, 0x5C]
  else if c = 0x20 ∨ c = 0x21 ∨ (0x23 ≤ c ∧ c ≤ 0x5B) ∨ (0x5D ≤ c ∧ c ≤ 0x10FFFF) then utf8Encode c
  else [0x5C, 0x75, hexLower (c / 4096 % 16), hexLower (c / 256 % 16), hexLower (c / 16 % 16),
    hexLower (c % 16)]

/-- `CCDToString` of §5.8.1.1, on a string given as its code points. -/
def ccdToString (s : List Nat) : List UInt8 := [0x22] ++ s.flatMap ccdChar ++ [0x22]

def ascii (s : String) : List UInt8 := s.toUTF8.toList

/-- The code points of an ASCII byte string. -/
def codePoints (bs : List UInt8) : List Nat := bs.map UInt8.toNat

/-- The byte string `expected` of §5.8.1.2 for type `"webauthn.get"`, the given challenge and
origin, and no `topOrigin` (steps 2–10 and 12). -/
def limitedExpected (challenge : List UInt8) (origin : List Nat) : List UInt8 :=
  ascii "{\"type\":" ++ ccdToString (Json.key "webauthn.get") ++
  ascii ",\"challenge\":" ++ ccdToString (codePoints (base64url challenge)) ++
  ascii ",\"origin\":" ++ ccdToString origin ++
  ascii ",\"crossOrigin\":" ++ ascii "false"

/-- §5.8.1.2, steps 13–15: `expected` is a prefix and is followed by `}` or `,`. -/
def limitedVerify (cdj challenge : List UInt8) (origin : List Nat) : Bool :=
  let e := limitedExpected challenge origin
  cdj.take e.length == e && (cdj[e.length]? == some 0x7D || cdj[e.length]? == some 0x2C)

/-- The client data checks of §7.2, read both ways (see the module header). -/
def clientDataOk (cdj challenge : List UInt8) (origin : List Nat) : Bool :=
  limitedVerify cdj challenge origin &&
  match Json.parse cdj with
  | some (.obj ms) =>
    Json.uniqueStr ms (Json.key "type") (Json.key "webauthn.get") &&
    Json.uniqueStr ms (Json.key "challenge") (codePoints (base64url challenge)) &&
    Json.uniqueStr ms (Json.key "origin") (origin.flatMap Json.utf16) &&
    Json.uniqueBool ms (Json.key "crossOrigin") false &&
    Json.absent ms (Json.key "topOrigin")
  | _ => false

/-! ## Authenticator data (§6.1) -/

def rpIdHash (ad : List UInt8) : List UInt8 := ad.take 32

def flags (ad : List UInt8) : UInt8 := ad.getD 32 0

/-- The signature counter, a 32-bit big-endian number. -/
def signCount (ad : List UInt8) : Nat := beNat ((ad.drop 33).take 4)

def flagUP : UInt8 := 0x01
def flagUV : UInt8 := 0x04
def flagBE : UInt8 := 0x08
def flagBS : UInt8 := 0x10
def flagAT : UInt8 := 0x40
def flagED : UInt8 := 0x80


def hasFlag (ad : List UInt8) (f : UInt8) : Bool := flags ad &&& f != 0

/-- §6.1: AT says attested credential data follows the counter, ED that extensions do. An
assertion's authenticator data carries no attested credential data, and has extensions exactly
when it is longer than the 37 bytes of `rpIdHash ‖ flags ‖ signCount`. -/
def authDataShapeOk (ad : List UInt8) : Bool :=
  !hasFlag ad flagAT && (hasFlag ad flagED == decide (37 < ad.length))

/-- §7.2 on the signature counter, with the strict policy. -/
def counterOk (count stored : Nat) : Bool := (count == 0 && stored == 0) || stored < count

/-! ## The relation -/

structure Statement where
  rpId : List UInt8
  /-- The challenge bytes the RP issued. -/
  challenge : List UInt8
  /-- The expected origin. A `String`, so its code points are Unicode scalar values: CCDToString
  is defined on those, and the clientDataJSON automaton's theorem needs it. -/
  origin : String
  /-- The counter stored for the credential: a 32-bit number, as the authenticator's (§6.1). -/
  storedSignCount : UInt32
  requireUV : Bool
  /-- `SHA-256(credentialPublicKey ‖ blind)`, stored by the RP at registration. -/
  keyCommitment : Vector UInt8 32

structure Assertion where
  authData : List UInt8
  clientDataJSON : List UInt8
  /-- The COSE_Key bytes of the credential public key. -/
  credentialPublicKey : List UInt8
  blind : List UInt8
  /-- The signature `(r, s)`; its DER encoding is not part of the relation. -/
  sigR : Nat
  sigS : Nat

/-- The code points of the expected origin. -/
def Statement.originCps (st : Statement) : List Nat := st.origin.toList.map Char.toNat

theorem Statement.originCps_scalar (st : Statement) : ∀ c ∈ st.originCps, c ≤ 0x10FFFF := by
  intro c hc
  simp only [Statement.originCps, List.mem_map] at hc
  obtain ⟨ch, _, rfl⟩ := hc
  have := ch.valid
  simp only [Char.toNat, UInt32.isValidChar, Nat.isValidChar] at this ⊢
  omega

/-- The message the authenticator signs, §6.3.3: `authData ‖ SHA-256(clientDataJSON)`. -/
def signedMessage (a : Assertion) : List UInt8 := a.authData ++ sha256 a.clientDataJSON

/-- FIPS 180-4 hashes messages below `2^64` bits: `sha256` writes the bit count in 64 bits, so it
is SHA-256 only on messages below `2^61` bytes. The relation hashes the RP ID, the
clientDataJSON, the signed message and the committed key with its blinding bytes, and requires
all four below that. -/
def hashLengthsOk (st : Statement) (a : Assertion) : Bool :=
  decide (st.rpId.length < 2 ^ 61) && decide (a.clientDataJSON.length < 2 ^ 61) &&
  decide ((signedMessage a).length < 2 ^ 61) && decide ((a.credentialPublicKey ++ a.blind).length < 2 ^ 61)

/-- **An assertion verifies for a statement.** -/
def verifies (st : Statement) (a : Assertion) : Bool :=
  decide (37 ≤ a.authData.length) &&
  authDataShapeOk a.authData &&
  hashLengthsOk st a &&
  clientDataOk a.clientDataJSON st.challenge st.originCps &&
  rpIdHash a.authData == sha256 st.rpId &&
  hasFlag a.authData flagUP &&
  (!st.requireUV || hasFlag a.authData flagUV) &&
  (!hasFlag a.authData flagBS || hasFlag a.authData flagBE) &&
  counterOk (signCount a.authData) st.storedSignCount.toNat &&
  a.blind.length == 32 &&
  sha256 (a.credentialPublicKey ++ a.blind) == st.keyCommitment.toList &&
  match es256Key a.credentialPublicKey with
  | some q => ecdsaP256Verify q (beNat (sha256 (signedMessage a))) a.sigR a.sigS
  | none => false

/-- The statement the proof establishes: some assertion verifies. -/
def Relation (st : Statement) : Prop := ∃ a : Assertion, verifies st a = true

/-- The checks of `verifies`, named, in its order. `verifies_eq_all` says `verifies` is that every
one passes; test vectors use `failing` to say which check a negative vector breaks. -/
def checks (st : Statement) (a : Assertion) : List (String × Bool) :=
  [ ("authDataLength", decide (37 ≤ a.authData.length)),
    ("authDataShape", authDataShapeOk a.authData),
    ("hashLengths", hashLengthsOk st a),
    ("clientData", clientDataOk a.clientDataJSON st.challenge st.originCps),
    ("rpIdHash", rpIdHash a.authData == sha256 st.rpId),
    ("userPresent", hasFlag a.authData flagUP),
    ("userVerified", !st.requireUV || hasFlag a.authData flagUV),
    ("backupState", !hasFlag a.authData flagBS || hasFlag a.authData flagBE),
    ("signCount", counterOk (signCount a.authData) st.storedSignCount.toNat),
    ("blindLength", a.blind.length == 32),
    ("keyCommitment", sha256 (a.credentialPublicKey ++ a.blind) == st.keyCommitment.toList),
    ("signature", match es256Key a.credentialPublicKey with
      | some q => ecdsaP256Verify q (beNat (sha256 (signedMessage a))) a.sigR a.sigS
      | none => false) ]

/-- The names of the checks `a` fails. -/
def failing (st : Statement) (a : Assertion) : List String :=
  (checks st a).filterMap fun c => if c.2 then none else some c.1

theorem verifies_eq_all (st : Statement) (a : Assertion) :
    verifies st a = (checks st a).all (·.2) := by
  simp only [verifies, checks, List.all_cons, List.all_nil, Bool.and_true, Bool.and_assoc]

/-- An assertion that verifies hashes only messages SHA-256 is defined on: the RP ID, the
clientDataJSON, the signed message and the committed key with its blinding bytes are each below
`2^61` bytes. -/
theorem verifies_hash_lengths (st : Statement) (a : Assertion) (h : verifies st a = true) :
    st.rpId.length < 2 ^ 61 ∧ a.clientDataJSON.length < 2 ^ 61 ∧ (signedMessage a).length < 2 ^ 61 ∧
      (a.credentialPublicKey ++ a.blind).length < 2 ^ 61 := by
  rw [verifies_eq_all] at h
  have hh : hashLengthsOk st a = true :=
    List.all_eq_true.mp h ("hashLengths", hashLengthsOk st a) (by simp [checks])
  simp only [hashLengthsOk, Bool.and_eq_true, decide_eq_true_eq] at hh
  exact ⟨hh.1.1.1, hh.1.1.2, hh.1.2, hh.2⟩

theorem verifies_iff_failing_nil (st : Statement) (a : Assertion) :
    verifies st a = true ↔ failing st a = [] := by
  rw [verifies_eq_all]
  simp only [failing, List.all_eq_true, List.filterMap_eq_nil_iff, ite_eq_left_iff,
    reduceCtorEq, imp_false, Decidable.not_not]

/-! ## Known answers on the client data -/

private def cdjOf (s : String) : List UInt8 := ascii s

private def chal : List UInt8 := ascii "test-challenge-bytes"
private def origin : List Nat := codePoints (ascii "https://example.com")

-- base64url("test-challenge-bytes") = "dGVzdC1jaGFsbGVuZ2UtYnl0ZXM"
#guard base64url chal == ascii "dGVzdC1jaGFsbGVuZ2UtYnl0ZXM"
-- CCDToString: an escaped quote and backslash, a control character as `\u`, a non-ASCII scalar
-- as UTF-8 (the Rust prover's `ccd_to_string` test checks the same bytes)
#guard ccdToString [0x61, 0x22, 0x62, 0x5C, 0x63, 0x01, 0x64, 0xE9] ==
  [0x22, 0x61, 0x5C, 0x22, 0x62, 0x5C, 0x5C, 0x63, 0x5C, 0x75, 0x30, 0x30, 0x30, 0x31, 0x64, 0xC3, 0xA9, 0x22]

private def good : String :=
  "{\"type\":\"webauthn.get\",\"challenge\":\"dGVzdC1jaGFsbGVuZ2UtYnl0ZXM\"," ++
  "\"origin\":\"https://example.com\",\"crossOrigin\":false}"

#guard clientDataOk (cdjOf good) chal origin
-- what Chrome appends
#guard clientDataOk (cdjOf ("{\"type\":\"webauthn.get\",\"challenge\":\"dGVzdC1jaGFsbGVuZ2UtYnl0ZXM\"," ++
  "\"origin\":\"https://example.com\",\"crossOrigin\":false,\"other_keys_can_be_added_here\":" ++
  "\"do not compare clientDataJSON against a template. See https://goo.gl/yabPex\"}")) chal origin
-- a second origin after the prefix: limited verification passes, the JSON reading does not
#guard limitedVerify (cdjOf ("{\"type\":\"webauthn.get\",\"challenge\":\"dGVzdC1jaGFsbGVuZ2UtYnl0ZXM\"," ++
  "\"origin\":\"https://example.com\",\"crossOrigin\":false,\"origin\":\"https://evil.com\"}")) chal origin
#guard !clientDataOk (cdjOf ("{\"type\":\"webauthn.get\",\"challenge\":\"dGVzdC1jaGFsbGVuZ2UtYnl0ZXM\"," ++
  "\"origin\":\"https://example.com\",\"crossOrigin\":false,\"origin\":\"https://evil.com\"}")) chal origin
-- the same with the key escaped, which a byte search for `"origin"` misses
#guard !clientDataOk (cdjOf ("{\"type\":\"webauthn.get\",\"challenge\":\"dGVzdC1jaGFsbGVuZ2UtYnl0ZXM\"," ++
  "\"origin\":\"https://example.com\",\"crossOrigin\":false,\"\\u006frigin\":\"https://evil.com\"}")) chal origin
-- malformed after a correct prefix: limited verification passes, the parse does not
#guard limitedVerify (cdjOf ("{\"type\":\"webauthn.get\",\"challenge\":\"dGVzdC1jaGFsbGVuZ2UtYnl0ZXM\"," ++
  "\"origin\":\"https://example.com\",\"crossOrigin\":false,\"x\":}")) chal origin
#guard !clientDataOk (cdjOf ("{\"type\":\"webauthn.get\",\"challenge\":\"dGVzdC1jaGFsbGVuZ2UtYnl0ZXM\"," ++
  "\"origin\":\"https://example.com\",\"crossOrigin\":false,\"x\":}")) chal origin
-- wrong challenge, wrong type, cross-origin
#guard !clientDataOk (cdjOf good) (ascii "another-challenge") origin
#guard !clientDataOk (cdjOf (good.replace "webauthn.get" "webauthn.create")) chal origin
#guard !clientDataOk (cdjOf (good.replace "false" "true")) chal origin

end PanZk.Passkey
