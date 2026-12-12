import Dsig.Ir.UnifiedSatAndDcbor
import Dsig.Emit.TurboShake

/-! # `Dsig.Emit.DcborEmit` — Canonical `.dsig.cbor` Wire Emitter & Structural-Recursion RFC 9861 `TurboSHAKE256`

Provides the sole wire serialization and pinning layer for `CanonicalDescriptor`:
1. The 32-byte `TurboSHAKE256` pin domain (`PIN_DOMAIN = 0x21`); the sponge is `Dsig.Emit.TurboShake`
   (`turboShake256_rfc9861_kat` checks it against RFC 9861).
2. Verified `.dsig.cbor` byte serializer and 32-byte `TurboSHAKE256` pin generator
   (`descriptorCborBytesAndPin`), backed directly by `Dsig.Ir.encodeDescriptor` / `decodeDescriptor`
   and `Dsig.Emit.Dcbor.decode_encode` / `encode_decode`.
-/
namespace Dsig.Emit

open Dsig.Piop
open Dsig.Ir

set_option autoImplicit false

def maxCanonBytes : Nat := 1 <<< 24
def pinDomain : UInt8 := 0x21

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

/-- Canonical `.dsig.cbor` wire bytes and 32-byte `TurboSHAKE256` (`0x21`) pin. -/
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
