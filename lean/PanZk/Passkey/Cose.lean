import Dsig.Emit.Dcbor
import PanZk.Passkey.Sha256

/-! # The COSE_Key of an ES256 credential

A WebAuthn credential public key is a COSE_Key (RFC 9052 §7) in CTAP2 canonical CBOR. For an
ES256 key it is the map

    { 1: 2,  3: -7,  -1: 1,  -2: x,  -3: y }

(kty EC2, alg ES256, crv P-256, then the two 32-byte coordinates, RFC 9053 §7.1.1). `es256Key`
reads a byte string as that map with dsig's verified deterministic-CBOR decoder
(`Dsig.Emit.Dcbor.decode`, RFC 8949 §4.2.1), whose key order coincides with CTAP2's for these
five keys.

`es256Key_iff` is the parser construction: the byte strings that decode to such a map are
exactly `es256Template x y`, thirteen constant bytes around the two coordinates. So the proof
system decodes a secret COSE_Key by fixing thirteen of its bytes and reading the coordinates at
fixed offsets, and this theorem is why that is a decoder and not a guess. Keys with any other
entry (an optional `kid`, say) are outside the relation; they are rejected, never misread. -/

namespace PanZk.Passkey

open Dsig.Emit.Dcbor (Cbor decode enc decode_encode encode_decode)

set_option autoImplicit false

/-- The COSE_Key map of an ES256 key with coordinate bytes `x`, `y`. -/
def es256Map (x y : List UInt8) : Cbor :=
  .map [(.uint 1, .uint 2), (.uint 3, .nint 6), (.nint 0, .uint 1), (.nint 1, .bytes x),
    (.nint 2, .bytes y)]

/-- The public key `(x, y)` of an ES256 COSE_Key, as numbers. -/
def es256Key (bs : List UInt8) : Option (Nat × Nat) :=
  match decode bs with
  | some (.map [(.uint 1, .uint 2), (.uint 3, .nint 6), (.nint 0, .uint 1), (.nint 1, .bytes x),
      (.nint 2, .bytes y)]) =>
    if x.length = 32 ∧ y.length = 32 then some (beNat x, beNat y) else none
  | _ => none

/-- The encoding of `es256Map x y` for 32-byte coordinates. -/
def es256Template (x y : List UInt8) : List UInt8 :=
  [0xA5, 0x01, 0x02, 0x03, 0x26, 0x20, 0x01, 0x21, 0x58, 0x20] ++ x ++ [0x22, 0x58, 0x20] ++ y

theorem enc_es256Map (x y : List UInt8) (hx : x.length = 32) (hy : y.length = 32) :
    enc (es256Map x y) = es256Template x y := by
  simp [es256Map, es256Template, enc, Dsig.Emit.Dcbor.encM, Dsig.Emit.Dcbor.head,
    Dsig.Emit.Dcbor.be, hx, hy]

theorem wf_es256Map (x y : List UInt8) (hx : x.length = 32) (hy : y.length = 32) :
    Dsig.Emit.Dcbor.WF (es256Map x y) = true := by
  simp [es256Map, Dsig.Emit.Dcbor.WF, Dsig.Emit.Dcbor.WFM, Dsig.Emit.Dcbor.after, enc,
    Dsig.Emit.Dcbor.head, Dsig.Emit.Dcbor.bytesLt, hx, hy]

/-- **The ES256 COSE_Key decoder is a template match.** -/
theorem es256Key_iff (bs : List UInt8) (qx qy : Nat) :
    es256Key bs = some (qx, qy) ↔
      ∃ x y : List UInt8, x.length = 32 ∧ y.length = 32 ∧ bs = es256Template x y ∧
        beNat x = qx ∧ beNat y = qy := by
  constructor
  · intro h
    unfold es256Key at h
    split at h
    · rename_i x y hd
      split at h
      · rename_i hl
        obtain ⟨he, _⟩ := encode_decode bs _ hd
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        refine ⟨x, y, hl.1, hl.2, ?_, h.1, h.2⟩
        rw [← he]
        exact enc_es256Map x y hl.1 hl.2
      · cases h
    · cases h
  · rintro ⟨x, y, hx, hy, rfl, rfl, rfl⟩
    have hd : decode (es256Template x y) = some (es256Map x y) := by
      rw [← enc_es256Map x y hx hy]
      exact decode_encode _ (wf_es256Map x y hx hy)
    simp only [es256Key, hd, es256Map, hx, hy, and_self, ite_true]

/-- Tooth: the decoder is not a substring search. The same coordinates with the `alg` entry
changed to `-257` (RS256), or with the map's entries out of canonical order, decode to no ES256
key. -/
example :
    let x := List.replicate 32 (0x11 : UInt8)
    let y := List.replicate 32 (0x22 : UInt8)
    es256Key (es256Template x y) = some (beNat x, beNat y) ∧
    es256Key ([0xA5, 0x01, 0x02, 0x03, 0x39, 0x01, 0x00, 0x20, 0x01, 0x21, 0x58, 0x20] ++ x ++
      [0x22, 0x58, 0x20] ++ y) = none ∧
    es256Key ([0xA5, 0x03, 0x26, 0x01, 0x02, 0x20, 0x01, 0x21, 0x58, 0x20] ++ x ++
      [0x22, 0x58, 0x20] ++ y) = none := by
  decide

end PanZk.Passkey
