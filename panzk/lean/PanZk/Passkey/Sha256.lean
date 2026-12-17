import Dsig.Emit.Sha256Bytes

/-! # SHA-256 of a byte string, HMAC-SHA256, and base64url

`sha256` and its parts (`beBytes`, `sha256Pad`, `blocks64`, `sha256Iter`, ...) are dsig's
`Dsig.Sha256` (FIPS 180-4 over `sha256Compress`), exported into this namespace under the same
names. `hmacSha256` is RFC 2104 over it.

`base64url` is RFC 4648 §5 without the `=` padding, which is what WebAuthn calls "Base64url
Encoding". -/

namespace PanZk.Passkey

set_option autoImplicit false

export Dsig.Sha256 (beBytes beNat sha256Pad word32 blockWords blocks64 sha256Iter digestBytes
  sha256)

/-- Byte-wise XOR of a `64`-byte HMAC key block with `pad`. -/
def xorBlock64 (k : List UInt8) (pad : UInt8) : List UInt8 :=
  ((k.take 64) ++ List.replicate (64 - (k.take 64).length) 0).map (· ^^^ pad)

/-- RFC 2104 `HMAC-SHA256`. -/
def hmacSha256 (key msg : List UInt8) : List UInt8 :=
  let k := if 64 < key.length then sha256 key else key
  let inner := xorBlock64 k 0x36 ++ msg
  let outer := xorBlock64 k 0x5C ++ sha256 inner
  sha256 outer

/-! ## base64url -/

/-- RFC 4648 Table 2, the URL- and filename-safe alphabet. -/
def b64urlChar (v : Nat) : UInt8 :=
  if v < 26 then UInt8.ofNat (0x41 + v)
  else if v < 52 then UInt8.ofNat (0x61 + v - 26)
  else if v < 62 then UInt8.ofNat (0x30 + v - 52)
  else if v = 62 then 0x2D
  else 0x5F

/-- RFC 4648 §5 without padding: three bytes to four characters, and a final one or two bytes to
two or three. -/
def base64url : List UInt8 → List UInt8
  | a :: b :: c :: r =>
    let n := (a.toNat * 256 + b.toNat) * 256 + c.toNat
    [b64urlChar (n / 262144 % 64), b64urlChar (n / 4096 % 64), b64urlChar (n / 64 % 64),
      b64urlChar (n % 64)] ++ base64url r
  | [a, b] =>
    let n := (a.toNat * 256 + b.toNat) * 4
    [b64urlChar (n / 4096 % 64), b64urlChar (n / 64 % 64), b64urlChar (n % 64)]
  | [a] =>
    let n := a.toNat * 16
    [b64urlChar (n / 64 % 64), b64urlChar (n % 64)]
  | [] => []

/-! ## Known answers -/

private def ascii (s : String) : List UInt8 := s.toUTF8.toList

-- RFC 4648 §10, and the two characters where base64url differs from base64
#guard base64url (ascii "f") == ascii "Zg"
#guard base64url (ascii "fo") == ascii "Zm8"
#guard base64url (ascii "foo") == ascii "Zm9v"
#guard base64url (ascii "foobar") == ascii "Zm9vYmFy"
#guard base64url [0xFB, 0xFF] == ascii "-_8"

end PanZk.Passkey
