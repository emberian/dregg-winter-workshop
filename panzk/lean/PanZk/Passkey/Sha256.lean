import Dsig.Emit.RealCryptoDescriptors

/-! # SHA-256 of a byte string, and base64url

`sha256` is FIPS 180-4 SHA-256 on a byte string: the padding of §5.1.1, the parsing into
big-endian words of §5.2.1, and the iteration of §6.2.2 over dsig's `sha256Compress`, the
function `Dsig.Emit.RealCrypto.Sound.sha256Compress_sound_block` is stated about. Keeping the
compression function itself, rather than a copy, is what lets the coprocessor's theorem and the
relation meet.

`base64url` is RFC 4648 §5 without the `=` padding, which is what WebAuthn calls "Base64url
Encoding". -/

namespace PanZk.Passkey

open Dsig.Emit.RealCrypto (sha256Compress shaH0)

set_option autoImplicit false

/-- The `k` big-endian bytes of `n mod 256^k`. -/
def beBytes : Nat → Nat → List UInt8
  | 0, _ => []
  | k + 1, n => UInt8.ofNat (n / 256 ^ k % 256) :: beBytes k n

/-- The number a big-endian byte string denotes. -/
def beNat (bs : List UInt8) : Nat := bs.foldl (fun acc b => acc * 256 + b.toNat) 0

/-- FIPS 180-4 §5.1.1: `m ‖ 0x80 ‖ 0^k ‖ (8 |m|)` as 64 big-endian bits, to a multiple of 64
bytes. Messages are below `2^61` bytes. -/
def sha256Pad (m : List UInt8) : List UInt8 :=
  m ++ [0x80] ++ List.replicate ((119 - m.length % 64) % 64) 0 ++ beBytes 8 (8 * m.length)

/-- The big-endian word of four bytes. -/
def word32 (b0 b1 b2 b3 : UInt8) : UInt32 :=
  UInt32.ofNat (((b0.toNat * 256 + b1.toNat) * 256 + b2.toNat) * 256 + b3.toNat)

/-- FIPS 180-4 §5.2.1: a 64-byte block as sixteen big-endian words. -/
def blockWords (b : List UInt8) : Vector UInt32 16 :=
  Vector.ofFn fun i : Fin 16 =>
    word32 (b.getD (4 * i) 0) (b.getD (4 * i + 1) 0) (b.getD (4 * i + 2) 0) (b.getD (4 * i + 3) 0)

/-- The 64-byte blocks of a byte string. -/
def blocks64 (bs : List UInt8) : List (List UInt8) :=
  if _h : bs.length ≤ 64 then (if bs = [] then [] else [bs])
  else bs.take 64 :: blocks64 (bs.drop 64)
termination_by bs.length
decreasing_by simp only [List.length_drop]; omega

/-- The hash value after the blocks `bs`, from `h`. -/
def sha256Iter (h : Vector UInt32 8) (bs : List UInt8) : Vector UInt32 8 :=
  (blocks64 bs).foldl (fun h b => sha256Compress h (blockWords b)) h

/-- The 32 bytes of a hash value: its words, big-endian. -/
def digestBytes (h : Vector UInt32 8) : List UInt8 :=
  (List.finRange 8).flatMap fun i => beBytes 4 h[i].toNat

/-- FIPS 180-4 SHA-256. -/
def sha256 (m : List UInt8) : List UInt8 := digestBytes (sha256Iter shaH0 (sha256Pad m))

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

-- FIPS 180-4 examples (NIST CSRC): one block, the empty message, two blocks
#guard sha256 (ascii "abc") ==
  beBytes 32 0xba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad
#guard sha256 [] ==
  beBytes 32 0xe3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855
#guard sha256 (ascii "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq") ==
  beBytes 32 0x248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1
-- the padding boundary: 55 bytes fit one block, 56 need two
#guard (sha256Pad (List.replicate 55 0)).length == 64
#guard (sha256Pad (List.replicate 56 0)).length == 128

-- RFC 4648 §10, and the two characters where base64url differs from base64
#guard base64url (ascii "f") == ascii "Zg"
#guard base64url (ascii "fo") == ascii "Zm8"
#guard base64url (ascii "foo") == ascii "Zm9v"
#guard base64url (ascii "foobar") == ascii "Zm9vYmFy"
#guard base64url [0xFB, 0xFF] == ascii "-_8"

end PanZk.Passkey
