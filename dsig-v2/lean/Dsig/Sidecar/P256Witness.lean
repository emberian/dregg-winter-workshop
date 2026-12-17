import Dsig.Sidecar.P256
import Dsig.Sidecar.WeierstrassWitness
import Dsig.Emit.Sha256Bytes

/-!
# `Dsig.Sidecar.P256Witness` — the input vector of `P256.circuit` for a signature

`witness Q e r s` is `Weierstrass.witness` at P-256's instance with `y_R` the square root of
`r³ - 3 r + b` (`c^((p + 1) / 4)`, as `p ≡ 3 mod 4`) or its negative, whichever makes
`e G + r Q - s R` the identity by the complete formulas; `none` when neither does (for a valid
signature only when `x_R ≥ n`, so that `x_R ≠ r`, with probability about `2^-128`).

The `#guard`s show the circuit holds on RFC 6979 A.2.5's P-256/SHA-256 signature of `"sample"`
and on the `valid` passkey assertion of `panzk/crates/panzk-passkey/vectors/assertions.json`
(digest `SHA-256(authenticator_data ‖ SHA-256(client_data_json))`, key from the COSE key), so the
hypothesis of `p256Sidecar_sound` is satisfiable on real signatures; that both signatures verify
by the specification; and that the circuit fails on each vector with one bit of `e` changed.
`lake exe sidecar-emit` writes the vectors (`circuits/p256_rfc6979.wit`,
`circuits/p256_passkey.wit`).
-/

namespace Dsig.Sidecar.P256.Witness

open Dsig.Curves.P256 Dsig.Emit.P256

set_option autoImplicit false

/-- The two square roots of `r³ - 3 r + b`, when it is a square. -/
def roots (r : Nat) : List Nat :=
  let c := (r * r % p * r + p256.a * r + p256.b) % p
  let y := Nat.powMod c ((p + 1) / 4) p
  if y * y % p = c then [y, (p - y) % p] else []

/-- **The input vector** for key `Q`, digest `e` and signature `(r, s)`, or `none` if no
`R = (r, y)` closes the ladder. -/
def witness (Q : Nat × Nat) (e r s : Nat) : Option (Array K) :=
  ((roots r).find? fun y => (msm3 Q (r, y) e r s).Z == 0).map fun y => Weierstrass.witness inst Q e r s y

/-- RFC 6979 A.2.5: `SHA-256("sample")` signed by the key `rfc6979Q`. -/
def rfc6979 : Option (Array K) := witness rfc6979Q rfcE rfcR rfcS

/-! ## A passkey assertion -/

/-- The `valid` assertion's authenticator data (37 bytes) and client data JSON (132 bytes). -/
def passkeyAuthData : List UInt8 :=
  Dsig.Sha256.beBytes 37 0xa379a6f6eeafb9a55e378c118034e2751e682fab9f2d30ab13d2125586ce19471d0000002a
def passkeyClientData : List UInt8 :=
  Dsig.Sha256.beBytes 132 0x7b2274797065223a22776562617574686e2e676574222c226368616c6c656e6765223a2246734c6579636949796e5a427057396b5f4246505258484d35317767666449713379556e4e63616d795267222c226f726967696e223a2268747470733a2f2f6578616d706c652e636f6d222c2263726f73734f726967696e223a66616c73657d

/-- The digest WebAuthn signs: `SHA-256(authenticator_data ‖ SHA-256(client_data_json))`. -/
def passkeyE : Nat := Dsig.Sha256.beNat (Dsig.Sha256.sha256 (passkeyAuthData ++ Dsig.Sha256.sha256 passkeyClientData))

/-- The credential's COSE key (`-2` and `-3`, the affine coordinates). -/
def passkeyQ : Nat × Nat :=
  (0xf8f13697e42392a80e21b1274431239a49cd28b64f4489337edd8523336043b9,
   0x8e94927250ae2178cfe0a1bbe946c4ed8c5f7675233fd18a65efbe81558cea38)
def passkeyR : Nat := 0x5f9e851a09056469aa8f5f4cc59ca0aac2affa75caf0f422d1a1b41eba68b9a7
def passkeyS : Nat := 0x60fdda753356b6f530fb434968a38c70d260bbe43d38d86d90ea18af595f07ec

def passkey : Option (Array K) := witness passkeyQ passkeyE passkeyR passkeyS

#guard passkeyE == 0x06714cac271a6e2d9145f8eb4fcd0f79dabd5dc6907dcd2877f52038fc17867c
#guard ecdsaP256Verify rfc6979Q rfcE rfcR rfcS
#guard ecdsaP256Verify passkeyQ passkeyE passkeyR passkeyS

#guard (rfc6979.map (checksVanish circuit)) == some true
#guard (passkey.map (checksVanish circuit)) == some true

-- One bit of `e` changed in the committed slots: the circuit fails.
#guard (rfc6979.map fun a => checksVanish circuit (a.set! 513 ((1 : K) - a[513]!))) == some false
#guard (passkey.map fun a => checksVanish circuit (a.set! 700 ((1 : K) - a[700]!))) == some false
-- No `R = (r, y)` closes the ladder for the changed digest.
#guard (witness rfc6979Q (rfcE ^^^ 1) rfcR rfcS).isNone
#guard (witness passkeyQ (passkeyE ^^^ (1 <<< 200)) passkeyR passkeyS).isNone

#guard (rfc6979.map fun a => (encodeWitness a).size) == some (inSize * 32)
#guard (rfc6979.map fun a => fnv1a64 (encodeWitness a)) == some 15993139299446129691
#guard (passkey.map fun a => fnv1a64 (encodeWitness a)) == some 5879685311542080114

end Dsig.Sidecar.P256.Witness
