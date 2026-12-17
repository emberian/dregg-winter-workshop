import Dsig.Sidecar.Ed25519

/-!
# `Dsig.Sidecar.Ed25519Witness` — the input vector of `Ed25519.circuit` for a signature

`witness msg key sig` fills the 3343 input slots of `Ed25519.circuit` for a signature, following
the layout in `Dsig.Sidecar.Ed25519` with the same formulas (`Edwards.edAdd`, `Edwards.edDbl`,
`Ladder.ladder` over `Core.scalarPairs`, `Strict.times8`), and `checksVanish` evaluates the
circuit layer by layer on arrays. The `#guard` below shows the circuit holds on the witness of
RFC 8032's first test vector: the hypothesis of `ed25519Sidecar_sound` is satisfiable, and the
prover's witness generator has a reference (`lake exe sidecar-emit` also writes the vector).
-/

namespace Dsig.Sidecar.Ed25519.Witness

open Dsig.Curves Dsig.Curves.Fp25519 Dsig.Curves.FpOps Dsig.Curves.Edwards Dsig.Curves.Ladder
open Dsig.Curves.Verify Dsig.Curves.Core

set_option autoImplicit false

/-- Little-endian integer of bytes. -/
def leNat (bs : List UInt8) : Nat := bs.foldr (fun b acc => b.toNat + 256 * acc) 0

/-- A square root of `-1` modulo `p`. -/
def sqrtM1 : Nat := Nat.powMod 2 ((p - 1) / 4) p

/-- RFC 8032 section 5.1.3: the `x` of an encoding, if it decodes. -/
def decodeX (enc : Nat) : Option Nat :=
  let y := enc % 2 ^ 255
  let sign := enc / 2 ^ 255
  if p ≤ y then none else
  let u := (y * y + p - 1) % p
  let v := (dNat * y * y + 1) % p
  let x := u * Nat.powMod v 3 p * Nat.powMod (u * Nat.powMod v 7 p % p) ((p - 5) / 8) p % p
  let x := if v * x * x % p == u then some x
    else if v * x * x % p == (p - u) % p then some (x * sqrtM1 % p) else none
  x.bind fun x => if x == 0 && sign == 1 then none else some (if x % 2 == sign then x else p - x)

/-- `k = SHA-512(R || A || M)` read little-endian, modulo `L`. -/
def challenge (msg key sig : List UInt8) : Nat :=
  let words := Ed25519.beWords (Ed25519.hashedBytes msg key sig)
  let blocks := (List.range (words.length / 16)).map fun j => (words.drop (16 * j)).take 16
  Ed25519.digestLE (Ed25519.hashBlocks blocks) % ModL.ellNat

def ofN (x : Nat) : Fin p := Fin.ofNat p x

/-- Bits `0 .. n - 1` of `v` into the slots from `base`. -/
def putBits (a : Array (Fin p)) (base n v : Nat) : Array (Fin p) :=
  (List.range n).foldl (fun a t => a.set! (base + t) (if v.testBit t then 1 else 0)) a

/-- `v < c`: the bits of `c - 1 - v` and the carry of the low halves. -/
def putLt (a : Array (Fin p)) (z : LtWit) (v c : Nat) : Array (Fin p) :=
  let zv := c - 1 - v
  let a := putBits a z.base z.width zv
  a.set! z.carry (ofN ((v % 2 ^ 128 + zv % 2 ^ 128) / 2 ^ 128))

def putPt (a : Array (Fin p)) (base : Nat) (P : Pt) : Array (Fin p) :=
  ((a.set! base P.X).set! (base + 1) P.Y |>.set! (base + 2) P.Z).set! (base + 3) P.T

def finv (x : Fin p) : Fin p := ofN (Nat.powMod x.val (p - 2) p)

/-- **The input vector** for `(msg, key, sig)`, or `none` if an encoding does not decode. -/
def witness (msg key sig : List UInt8) : Option (Array (Fin p)) := do
  let aEnc := leNat key
  let rEnc := leNat (sig.take 32)
  let s := leNat (sig.drop 32)
  let k := challenge msg key sig
  let xa ← decodeX aEnc
  let xr ← decodeX rEnc
  let ya := aEnc % 2 ^ 255
  let yr := rEnc % 2 ^ 255
  let e2 := negAff (ofN xa) (ofN ya)
  let e3 := edAdd Bpt e2
  let a := (Array.replicate inSize (0 : Fin p)).set! 0 1
  let a := putBits a 1 256 aEnc
  let a := putBits a 257 256 rEnc
  let a := putBits a 513 256 k
  let a := putBits a 769 256 s
  let a := putBits a 1025 254 (xa / 2)
  let a := putBits a 1279 254 (xr / 2)
  let a := ((a.set! xA (ofN xa)).set! yA (ofN ya) |>.set! xR (ofN xr)).set! yR (ofN yr)
  let a := putPt (putPt a 1537 e2) 1541 e3
  let pairs := scalarPairs s k
  let (a, _) := (List.range 129).foldl (fun (acc : Array (Fin p) × Pt) c =>
    let a := putPt acc.1 (1545 + 4 * c) acc.2
    (a, ladder identity Bpt e2 e3 acc.2 ((pairs.drop (2 * c)).take 2))) (a, identity)
  let x8a := (Strict.times8 (Strict.aff (ofN xa) (ofN ya))).X
  let x8r := (Strict.times8 (Strict.aff (ofN xr) (ofN yr))).X
  let a := ((a.set! x8A x8a).set! x8R x8r |>.set! invA (finv x8a)).set! invR (finv x8r)
  let a := putLt a ltYA ya p
  let a := putLt a ltYR yr p
  let a := putLt a ltXA xa p
  let a := putLt a ltXR xr p
  let a := putLt a ltS s ModL.ellNat
  return a

/-! ## Evaluating a circuit on arrays -/

def sumArr {q : Nat} [NeZero q] (V : Array (Fin q)) (ts : List (Term q)) : Fin q :=
  ts.foldl (fun acc t => acc + t.coeff * V.getD t.left 0 * V.getD t.right 0) 0

/-- Every zero check of `c` vanishes on `input`, evaluated height by height. -/
def checksVanish {q : Nat} [NeZero q] (c : QCircuit q) (input : Array (Fin q)) : Bool :=
  (c.layers.foldl (fun (acc : Bool × Array (Fin q)) l =>
    (acc.1 && l.checks.all (fun chk => sumArr acc.2 chk == 0),
      (l.wires.map (sumArr acc.2)).toArray)) (true, input)).1

/-- RFC 8032 section 7.1, test 1 (empty message). -/
def tv1Key : List UInt8 :=
  [0xd7, 0x5a, 0x98, 0x01, 0x82, 0xb1, 0x0a, 0xb7, 0xd5, 0x4b, 0xfe, 0xd3, 0xc9, 0x64, 0x07, 0x3a,
   0x0e, 0xe1, 0x72, 0xf3, 0xda, 0xa6, 0x23, 0x25, 0xaf, 0x02, 0x1a, 0x68, 0xf7, 0x07, 0x51, 0x1a]
def tv1Sig : List UInt8 :=
  [0xe5, 0x56, 0x43, 0x00, 0xc3, 0x60, 0xac, 0x72, 0x90, 0x86, 0xe2, 0xcc, 0x80, 0x6e, 0x82, 0x8a,
   0x84, 0x87, 0x7f, 0x1e, 0xb8, 0xe5, 0xd9, 0x74, 0xd8, 0x73, 0xe0, 0x65, 0x22, 0x49, 0x01, 0x55,
   0x5f, 0xb8, 0x82, 0x15, 0x90, 0xa3, 0x3b, 0xac, 0xc6, 0x1e, 0x39, 0x70, 0x1c, 0xf9, 0xb4, 0x6b,
   0xd2, 0x5b, 0xf5, 0xf0, 0x59, 0x5b, 0xbe, 0x24, 0x65, 0x51, 0x41, 0x43, 0x8e, 0x7a, 0x10, 0x0b]

def tv1 : Option (Array (Fin p)) := witness [] tv1Key tv1Sig

/-- The vector as bytes: `inSize` field elements of 32 little-endian bytes. -/
def encodeWitness (a : Array (Fin p)) : ByteArray :=
  a.foldl (fun b x => putLE b 32 x.val) ByteArray.empty

#guard (tv1.map (checksVanish circuit)) == some true

/-! ## More real signatures -/

/-- Bytes of a hex string (two digits a byte; any other character ends the parse). -/
def hexBytes (s : String) : List UInt8 :=
  let digit (c : Char) : Nat :=
    if '0' ≤ c ∧ c ≤ '9' then c.toNat - '0'.toNat else if 'a' ≤ c ∧ c ≤ 'f' then c.toNat - 'a'.toNat + 10 else 0
  let rec go : List Char → List UInt8
    | a :: b :: rest => UInt8.ofNat (16 * digit a + digit b) :: go rest
    | _ => []
  go s.toList

/-- `(key, msg, sig)`: a Solana mainnet transaction signature (slot 482556690, transaction 7, the
fee payer's signature over the 150-byte message, as `getBlock` returned it on 2026-12-17; the same
vector `dsig-v2/crates/dsig-curves/tests/ed25519.rs` checks on the binary circuit) and RFC 8032
section 7.1 `TEST SHA(abc)`. -/
def realVectors : List (List UInt8 × List UInt8 × List UInt8) :=
  [ (hexBytes "aef8393c06d3b045a9071f237def201a60572a2bd620057ec5fad7aff9388d4a",
     hexBytes "01000103aef8393c06d3b045a9071f237def201a60572a2bd620057ec5fad7aff9388d4a8e19d6490e8744874bdbb235b4238919213ad0a2e7558d5c4ab301896c7d3aa6000000000000000000000000000000000000000000000000000000000000000063bde822657e0fd826dff4800505298c6f451472aecd70e21cec1caaa870b16101020200010c02000000466a2c0100000000",
     hexBytes "edf6eb48764f28246db961a22584d7519185c890f78964fb47df97c42980c1bb578e73a17cd98d2ce6bb5bc7240548c515b3281518901e6a4e8fcd6382cde104"),
    (hexBytes "ec172b93ad5e563bf4932c70e1245034c35467ef2efd4d64ebf819683467e2bf",
     hexBytes "ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f",
     hexBytes "dc2a4459e7369633a52b1bf277839a00201009a3efbf3ecb69bea2186c26b58909351fc9ac90b3ecfdfbc7c66431e0303dca179c138ac17ad9bef1177331a704") ]

/-- The input vectors of RFC 8032 test 1, the mainnet signature and `TEST SHA(abc)`, in that order. -/
def vectors : Option (List (Array (Fin p))) :=
  ((([], tv1Key, tv1Sig) :: realVectors.map fun (k, m, s) => (m, k, s)).mapM fun (m, k, s) => witness m k s)

#guard (vectors.map fun vs => vs.length == 3 && vs.all (checksVanish circuit)) == some true

end Dsig.Sidecar.Ed25519.Witness
