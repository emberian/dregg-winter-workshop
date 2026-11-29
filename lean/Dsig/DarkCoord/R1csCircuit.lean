import Dsig.DarkCoord.ClearingR1csEmit

/-! # `Dsig.DarkCoord.R1csCircuit` — a named R1CS tape with public wires, and its `.dsig.cbor`

The clearing tape (`ClearingR1csEmit`) has two public wires at fixed positions. The other
dark-coord relations have statement data (the epoch, expected digests, public totals) that must
be wires so that one emitted tape serves every statement of a shape: `R1csCircuit` carries the
tape, a name, and the list of public wire ids in the order the loader supplies their values.

Canonical encoding (RFC 8949 §4.2.1 key order): `"name"` (text), `"tape"` (the
`encodeR1csTape` map), `"public"` (array of ids), `"version"` (`2`). Proved: decode inverts
encode, encode inverts decode (`r1csCircuitCborWire_canonical_pin`: decoded bytes re-encode to
themselves, so the pin of the bytes is the pin of the circuit).
-/

namespace Dsig.DarkCoord

open Dsig.Piop
open Dsig.Emit

set_option autoImplicit false

structure R1csCircuit where
  name : List UInt8
  tape : R1csTape
  publicIds : List Nat
  deriving DecidableEq, Repr

private def cText (s : String) : Dcbor.Cbor := .text s.toByteArray.data.toList

private def cTextEq : Dcbor.Cbor → Dcbor.Cbor → Bool
  | .text a, .text b => a == b
  | _, _ => false

private theorem cTextEq_iff {c : Dcbor.Cbor} {s : String} :
    cTextEq c (cText s) = true ↔ c = cText s := by
  cases c <;> simp [cTextEq, cText, beq_iff_eq]

def encodeR1csCircuit (c : R1csCircuit) : Dcbor.Cbor :=
  .map [(cText "name", .text c.name),
        (cText "tape", encodeR1csTape c.tape),
        (cText "public", .array (Dsig.Ir.encodeNatList c.publicIds)),
        (cText "version", .uint 2)]

def decodeR1csCircuit : Dcbor.Cbor → Option R1csCircuit
  | .map [(k1, .text nm), (k2, tc), (k3, .array ps), (k4, .uint 2)] =>
    if cTextEq k1 (cText "name") && cTextEq k2 (cText "tape") &&
       cTextEq k3 (cText "public") && cTextEq k4 (cText "version") then
      match decodeR1csTape tc, Dsig.Ir.decodeNatList ps with
      | some t, some p => some ⟨nm, t, p⟩
      | _, _ => none
    else none
  | _ => none

theorem decodeR1csCircuit_encodeR1csCircuit (c : R1csCircuit) :
    decodeR1csCircuit (encodeR1csCircuit c) = some c := by
  rcases c with ⟨nm, t, ps⟩
  have h1 : cTextEq (cText "name") (cText "name") = true := by decide
  have h2 : cTextEq (cText "tape") (cText "tape") = true := by decide
  have h3 : cTextEq (cText "public") (cText "public") = true := by decide
  have h4 : cTextEq (cText "version") (cText "version") = true := by decide
  simp [encodeR1csCircuit, decodeR1csCircuit, h1, h2, h3, h4, decodeR1csTape_encodeR1csTape,
    Dsig.Ir.decodeNatList_encodeNatList]

theorem encodeR1csCircuit_decodeR1csCircuit {cb : Dcbor.Cbor} {c : R1csCircuit}
    (h : decodeR1csCircuit cb = some c) : encodeR1csCircuit c = cb := by
  unfold decodeR1csCircuit at h
  split at h
  · rename_i k1 nm k2 tc k3 ps k4
    split at h <;> rename_i hk
    · simp only [Bool.and_eq_true, cTextEq_iff] at hk
      rcases hk with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
      cases ht : decodeR1csTape tc <;> cases hp : Dsig.Ir.decodeNatList ps <;>
        rw [ht, hp] at h <;> cases h
      simp [encodeR1csCircuit, encodeR1csTape_decodeR1csTape ht,
        Dsig.Ir.encodeNatList_decodeNatList hp]
    · cases h
  · cases h

def encodeR1csCircuitBytes (c : R1csCircuit) : List UInt8 := Dcbor.enc (encodeR1csCircuit c)

def decodeR1csCircuitBytes (bs : List UInt8) : Option R1csCircuit :=
  (Dcbor.decode bs).bind decodeR1csCircuit

def r1csCircuitCborBytesAndPin (c : R1csCircuit) : ByteArray × String :=
  let byteList := encodeR1csCircuitBytes c
  (ByteArray.mk byteList.toArray, byteListToHexLower (turboShake256List byteList pinDomain 32))

theorem decodeR1csCircuitBytes_encodeR1csCircuitBytes (c : R1csCircuit)
    (hWF : Dcbor.WF (encodeR1csCircuit c) = true) :
    decodeR1csCircuitBytes (encodeR1csCircuitBytes c) = some c := by
  unfold decodeR1csCircuitBytes encodeR1csCircuitBytes
  rw [Dcbor.decode_encode (encodeR1csCircuit c) hWF, Option.bind_some]
  exact decodeR1csCircuit_encodeR1csCircuit c

theorem r1csCircuitCborWire_canonical_pin {bs : List UInt8} {c : R1csCircuit}
    (hDec : decodeR1csCircuitBytes bs = some c) :
    encodeR1csCircuitBytes c = bs ∧
    Dcbor.WF (encodeR1csCircuit c) = true ∧
    (r1csCircuitCborBytesAndPin c).2 = byteListToHexLower (turboShake256List bs pinDomain 32) := by
  unfold decodeR1csCircuitBytes at hDec
  cases hD : Dcbor.decode bs <;> rw [hD] at hDec
  · cases hDec
  · rename_i cb
    simp only [Option.bind_some] at hDec
    obtain ⟨hEncCb, hWfCb⟩ := Dcbor.encode_decode bs cb hD
    have hEq := encodeR1csCircuit_decodeR1csCircuit hDec
    have hEncBytes : encodeR1csCircuitBytes c = bs := by
      unfold encodeR1csCircuitBytes; rwa [hEq]
    exact ⟨hEncBytes, hEq ▸ hWfCb, by simp [r1csCircuitCborBytesAndPin, hEncBytes]⟩

end Dsig.DarkCoord
