import Dsig.Ir.UnifiedSatAndDcbor

/-! # `Dsig.Emit.DcborEmit` — Canonical `.dsig.cbor` Wire Emitter & Structural-Recursion RFC 9861 `TurboSHAKE256`

Provides the sole wire serialization and pinning layer for `CanonicalDescriptor`:
1. Pure total structural-recursion RFC 9861 `TurboSHAKE256` (`keccak_p[1600, 12]`, `PIN_DOMAIN = 0x1E`),
   free of `while` loops, `partial` definitions, or array-index bounds panics (`turboShake256_rfc9861_kat`).
2. Verified `.dsig.cbor` byte serializer and 32-byte `TurboSHAKE256` pin generator
   (`descriptorCborBytesAndPin`), backed directly by `Dsig.Ir.encodeDescriptor` / `decodeDescriptor`
   and `Dsig.Emit.Dcbor.decode_encode` / `encode_decode`.
-/
namespace Dsig.Emit

open Dsig.Piop
open Dsig.Ir

set_option autoImplicit false
attribute [local instance high] instBEqOfDecidableEq

def maxCanonBytes : Nat := 1 <<< 24
def pinDomain : UInt8 := 0x1E
def keccakRate : Nat := 136

private structure KeccakState where
  a00 : UInt64 := 0; a01 : UInt64 := 0; a02 : UInt64 := 0; a03 : UInt64 := 0; a04 : UInt64 := 0
  a05 : UInt64 := 0; a06 : UInt64 := 0; a07 : UInt64 := 0; a08 : UInt64 := 0; a09 : UInt64 := 0
  a10 : UInt64 := 0; a11 : UInt64 := 0; a12 : UInt64 := 0; a13 : UInt64 := 0; a14 : UInt64 := 0
  a15 : UInt64 := 0; a16 : UInt64 := 0; a17 : UInt64 := 0; a18 : UInt64 := 0; a19 : UInt64 := 0
  a20 : UInt64 := 0; a21 : UInt64 := 0; a22 : UInt64 := 0; a23 : UInt64 := 0; a24 : UInt64 := 0

private def rotl64 (x r : UInt64) : UInt64 :=
  if r == 0 then x else (x <<< r) ||| (x >>> (64 - r))

private def keccakRound (s : KeccakState) (rc : UInt64) : KeccakState :=
  let c0 := s.a00 ^^^ s.a05 ^^^ s.a10 ^^^ s.a15 ^^^ s.a20
  let c1 := s.a01 ^^^ s.a06 ^^^ s.a11 ^^^ s.a16 ^^^ s.a21
  let c2 := s.a02 ^^^ s.a07 ^^^ s.a12 ^^^ s.a17 ^^^ s.a22
  let c3 := s.a03 ^^^ s.a08 ^^^ s.a13 ^^^ s.a18 ^^^ s.a23
  let c4 := s.a04 ^^^ s.a09 ^^^ s.a14 ^^^ s.a19 ^^^ s.a24
  let d0 := c4 ^^^ rotl64 c1 1; let d1 := c0 ^^^ rotl64 c2 1; let d2 := c1 ^^^ rotl64 c3 1
  let d3 := c2 ^^^ rotl64 c4 1; let d4 := c3 ^^^ rotl64 c0 1
  let t00 := s.a00 ^^^ d0; let t01 := s.a01 ^^^ d1; let t02 := s.a02 ^^^ d2; let t03 := s.a03 ^^^ d3; let t04 := s.a04 ^^^ d4
  let t05 := s.a05 ^^^ d0; let t06 := s.a06 ^^^ d1; let t07 := s.a07 ^^^ d2; let t08 := s.a08 ^^^ d3; let t09 := s.a09 ^^^ d4
  let t10 := s.a10 ^^^ d0; let t11 := s.a11 ^^^ d1; let t12 := s.a12 ^^^ d2; let t13 := s.a13 ^^^ d3; let t14 := s.a14 ^^^ d4
  let t15 := s.a15 ^^^ d0; let t16 := s.a16 ^^^ d1; let t17 := s.a17 ^^^ d2; let t18 := s.a18 ^^^ d3; let t19 := s.a19 ^^^ d4
  let t20 := s.a20 ^^^ d0; let t21 := s.a21 ^^^ d1; let t22 := s.a22 ^^^ d2; let t23 := s.a23 ^^^ d3; let t24 := s.a24 ^^^ d4
  let b00 := t00;            let b01 := rotl64 t06 44; let b02 := rotl64 t12 43; let b03 := rotl64 t18 21; let b04 := rotl64 t24 14
  let b05 := rotl64 t03 28;  let b06 := rotl64 t09 20; let b07 := rotl64 t10 3;  let b08 := rotl64 t16 45; let b09 := rotl64 t22 61
  let b10 := rotl64 t01 1;   let b11 := rotl64 t07 6;  let b12 := rotl64 t13 25; let b13 := rotl64 t19 8;  let b14 := rotl64 t20 18
  let b15 := rotl64 t04 27;  let b16 := rotl64 t05 36; let b17 := rotl64 t11 10; let b18 := rotl64 t17 15; let b19 := rotl64 t23 56
  let b20 := rotl64 t02 62;  let b21 := rotl64 t08 55; let b22 := rotl64 t14 39; let b23 := rotl64 t15 41; let b24 := rotl64 t21 2
  { a00 := (b00 ^^^ ((~~~ b01) &&& b02)) ^^^ rc
    a01 := b01 ^^^ ((~~~ b02) &&& b03); a02 := b02 ^^^ ((~~~ b03) &&& b04)
    a03 := b03 ^^^ ((~~~ b04) &&& b00); a04 := b04 ^^^ ((~~~ b00) &&& b01)
    a05 := b05 ^^^ ((~~~ b06) &&& b07); a06 := b06 ^^^ ((~~~ b07) &&& b08)
    a07 := b07 ^^^ ((~~~ b08) &&& b09); a08 := b08 ^^^ ((~~~ b09) &&& b05)
    a09 := b09 ^^^ ((~~~ b05) &&& b06); a10 := b10 ^^^ ((~~~ b11) &&& b12)
    a11 := b11 ^^^ ((~~~ b12) &&& b13); a12 := b12 ^^^ ((~~~ b13) &&& b14)
    a13 := b13 ^^^ ((~~~ b14) &&& b10); a14 := b14 ^^^ ((~~~ b10) &&& b11)
    a15 := b15 ^^^ ((~~~ b16) &&& b17); a16 := b16 ^^^ ((~~~ b17) &&& b18)
    a17 := b17 ^^^ ((~~~ b18) &&& b19); a18 := b18 ^^^ ((~~~ b19) &&& b15)
    a19 := b19 ^^^ ((~~~ b15) &&& b16); a20 := b20 ^^^ ((~~~ b21) &&& b22)
    a21 := b21 ^^^ ((~~~ b22) &&& b23); a22 := b22 ^^^ ((~~~ b23) &&& b24)
    a23 := b23 ^^^ ((~~~ b24) &&& b20); a24 := b24 ^^^ ((~~~ b20) &&& b21) }

private def keccakP12 (s0 : KeccakState) : KeccakState :=
  let s1  := keccakRound s0  0x000000008000808B
  let s2  := keccakRound s1  0x800000000000008B
  let s3  := keccakRound s2  0x8000000000008089
  let s4  := keccakRound s3  0x8000000000008003
  let s5  := keccakRound s4  0x8000000000008002
  let s6  := keccakRound s5  0x8000000000000080
  let s7  := keccakRound s6  0x000000000000800A
  let s8  := keccakRound s7  0x800000008000000A
  let s9  := keccakRound s8  0x8000000080008081
  let s10 := keccakRound s9  0x8000000000008080
  let s11 := keccakRound s10 0x0000000080000001
  keccakRound s11 0x8000000080008008

private def xorLaneKs (s : KeccakState) (lane : Nat) (v : UInt64) : KeccakState :=
  match lane with
  | 0  => { s with a00 := s.a00 ^^^ v } | 1  => { s with a01 := s.a01 ^^^ v }
  | 2  => { s with a02 := s.a02 ^^^ v } | 3  => { s with a03 := s.a03 ^^^ v }
  | 4  => { s with a04 := s.a04 ^^^ v } | 5  => { s with a05 := s.a05 ^^^ v }
  | 6  => { s with a06 := s.a06 ^^^ v } | 7  => { s with a07 := s.a07 ^^^ v }
  | 8  => { s with a08 := s.a08 ^^^ v } | 9  => { s with a09 := s.a09 ^^^ v }
  | 10 => { s with a10 := s.a10 ^^^ v } | 11 => { s with a11 := s.a11 ^^^ v }
  | 12 => { s with a12 := s.a12 ^^^ v } | 13 => { s with a13 := s.a13 ^^^ v }
  | 14 => { s with a14 := s.a14 ^^^ v } | 15 => { s with a15 := s.a15 ^^^ v }
  | 16 => { s with a16 := s.a16 ^^^ v } | 17 => { s with a17 := s.a17 ^^^ v }
  | 18 => { s with a18 := s.a18 ^^^ v } | 19 => { s with a19 := s.a19 ^^^ v }
  | 20 => { s with a20 := s.a20 ^^^ v } | 21 => { s with a21 := s.a21 ^^^ v }
  | 22 => { s with a22 := s.a22 ^^^ v } | 23 => { s with a23 := s.a23 ^^^ v }
  | _  => { s with a24 := s.a24 ^^^ v }

private def getLaneKs (s : KeccakState) : Nat → UInt64
  | 0  => s.a00 | 1  => s.a01 | 2  => s.a02 | 3  => s.a03 | 4  => s.a04
  | 5  => s.a05 | 6  => s.a06 | 7  => s.a07 | 8  => s.a08 | 9  => s.a09
  | 10 => s.a10 | 11 => s.a11 | 12 => s.a12 | 13 => s.a13 | 14 => s.a14
  | 15 => s.a15 | 16 => s.a16 | 17 => s.a17 | 18 => s.a18 | 19 => s.a19
  | 20 => s.a20 | 21 => s.a21 | 22 => s.a22 | 23 => s.a23 | _  => s.a24

private def xorByteKs (s : KeccakState) (pos : Nat) (b : UInt8) : KeccakState :=
  let shift := ((pos % 8) * 8).toUInt64
  xorLaneKs s (pos / 8) (b.toUInt64 <<< shift)

private def absorbByteList : List UInt8 → KeccakState → Nat → KeccakState × Nat
  | [], st, pos => (st, pos)
  | b :: bs, st, pos =>
    let st' := xorByteKs st pos b
    let pos' := pos + 1
    if pos' == keccakRate then absorbByteList bs (keccakP12 st') 0
    else absorbByteList bs st' pos'

private def squeezeByteList : Nat → Nat → KeccakState → List UInt8
  | 0, _, _ => []
  | rem + 1, pos, st =>
    let lane := getLaneKs st (pos / 8)
    let shift := ((pos % 8) * 8).toUInt64
    let outB := (lane >>> shift).toUInt8
    let pos' := pos + 1
    if pos' == keccakRate && rem > 0 then outB :: squeezeByteList rem 0 (keccakP12 st)
    else outB :: squeezeByteList rem pos' st

/-- Pure total structural-recursion `TurboSHAKE256` on `List UInt8`. -/
def turboShake256List (bytes : List UInt8) (domain : UInt8) (outLen : Nat) : List UInt8 :=
  let (st, pos) := absorbByteList bytes {} 0
  let stPad := xorByteKs (xorByteKs st pos domain) (keccakRate - 1) 0x80
  squeezeByteList outLen 0 (keccakP12 stPad)

def turboShake256 (data : ByteArray) (domain : UInt8) (outLen : Nat) : ByteArray :=
  ByteArray.mk (turboShake256List data.data.toList domain outLen).toArray

private def hexDigitLower (n : UInt8) : UInt8 :=
  let v := n &&& 0x0F
  if v < 10 then 48 + v else 87 + v

private def byteListToHexChars : List UInt8 → List Char
  | [] => []
  | b :: bs =>
    Char.ofNat (hexDigitLower (b >>> 4)).toNat ::
    Char.ofNat (hexDigitLower b).toNat ::
    byteListToHexChars bs

def byteListToHexLower (bs : List UInt8) : String :=
  String.ofList (byteListToHexChars bs)

def bytesToHexLower (bs : ByteArray) : String :=
  byteListToHexLower bs.data.toList

theorem turboShake256_rfc9861_kat :
    bytesToHexLower (turboShake256 ByteArray.empty 0x1F 32) =
      "367a329dafea871c7802ec67f905ae13c57695dc2c6663c61035f59a18f8e7db" := by
  decide

/-- Canonical wire byte encoding of `d : CanonicalDescriptor` into RFC 8949 §4.2 Deterministic CBOR. -/
def descriptorToCbor (d : CanonicalDescriptor) : Dcbor.Cbor :=
  encodeDescriptor d

/-- Canonical `.dsig.cbor` wire bytes and 32-byte `TurboSHAKE256` (`0x1E`) pin. -/
def descriptorCborBytesAndPin (d : CanonicalDescriptor) : ByteArray × String :=
  let byteList := encodeDescriptorBytes d
  let pin := byteListToHexLower (turboShake256List byteList pinDomain 32)
  (ByteArray.mk byteList.toArray, pin)

def descriptorPin (d : CanonicalDescriptor) : String :=
  (descriptorCborBytesAndPin d).2

/-- Wire-level verification theorem: any `.dsig.cbor` byte payload accepted by `decodeDescriptorBytes`
    re-encodes byte-for-byte to the identical canonical byte slice and `TurboSHAKE256` pin. -/
theorem descriptorCborWire_canonical_pin {bs : List UInt8} {d : CanonicalDescriptor}
    (hDec : decodeDescriptorBytes bs = some d) :
    encodeDescriptorBytes d = bs ∧
    Dcbor.WF (encodeDescriptor d) = true ∧
    descriptorPin d = byteListToHexLower (turboShake256List bs pinDomain 32) := by
  obtain ⟨hEnc, hWF⟩ := encodeDescriptorBytes_decodeDescriptorBytes hDec
  exact ⟨hEnc, hWF, by simp [descriptorPin, descriptorCborBytesAndPin, hEnc]⟩

end Dsig.Emit
