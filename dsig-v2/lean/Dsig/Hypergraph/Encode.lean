import Dsig.Hypergraph.Ir
import Dsig.Emit.Dcbor
import Dsig.Emit.DcborEmit

/-! # `Dsig.Hypergraph.Encode`: the canonical `.dsig.cbor` wire form of an `Hg`

One RFC 8949 §4.2 map, keys in canonical order (length, then bytes):

| key | value |
|---|---|
| `"ops"` | one array per op: `[tag, fields..]`, tags `0..8` in the order of `Op` |
| `"wires"` | `0` (`Field`) or `1` (`Index`) per wire |
| `"inputs"`, `"params"`, `"outputs"`, `"s_wires"`, `"t_wires"` | unsigned integers |
| `"version"` | `1` |
| `"s_offsets"`, `"t_offsets"` | unsigned integers |

Field elements are their canonical residues (`< p61`), booleans `0`/`1`. The Rust loader
(`crates/dsig-hypergraph/src/open_hypergraph/loader.rs`) reads exactly this shape.
`decodeHg_encodeHg` and `encodeHg_decodeHg` make the wire form a bijection on decodable values,
and `hgCborWire_canonical_pin` ties a decoded value's pin to the bytes it came from.
-/
namespace Dsig.Hypergraph

open Dsig.Piop
open Dsig.Emit

set_option autoImplicit false

private def hText (s : String) : Dcbor.Cbor := .text s.toByteArray.data.toList

private def hTextEq : Dcbor.Cbor → Dcbor.Cbor → Bool
  | .text a, .text b => a == b
  | _, _ => false

private theorem hTextEq_iff {c : Dcbor.Cbor} {s : String} :
    hTextEq c (hText s) = true ↔ c = hText s := by
  cases c <;> simp [hTextEq, hText, beq_iff_eq]

def encodeBool (b : Bool) : Nat := if b then 1 else 0

def encodeOp : Op → Dcbor.Cbor
  | .const c => .array [.uint 0, .uint c.val]
  | .add => .array [.uint 1]
  | .scale c => .array [.uint 2, .uint c.val]
  | .mul => .array [.uint 3]
  | .matVec r c o => .array [.uint 4, .uint r, .uint c, .uint o]
  | .varMatVec r c t => .array [.uint 5, .uint r, .uint c, .uint (encodeBool t)]
  | .outer r c => .array [.uint 6, .uint r, .uint c]
  | .rankOneUpdate d a => .array [.uint 7, .uint d, .uint a.val]
  | .lookup len o => .array [.uint 8, .uint len, .uint o]
  | .gateIndex => .array [.uint 9]

def decodeOp : Dcbor.Cbor → Option Op
  | .array [.uint 0, .uint c] => if h : c < p61 then some (.const ⟨c, h⟩) else none
  | .array [.uint 1] => some .add
  | .array [.uint 2, .uint c] => if h : c < p61 then some (.scale ⟨c, h⟩) else none
  | .array [.uint 3] => some .mul
  | .array [.uint 4, .uint r, .uint c, .uint o] => some (.matVec r c o)
  | .array [.uint 5, .uint r, .uint c, .uint 0] => some (.varMatVec r c false)
  | .array [.uint 5, .uint r, .uint c, .uint 1] => some (.varMatVec r c true)
  | .array [.uint 6, .uint r, .uint c] => some (.outer r c)
  | .array [.uint 7, .uint d, .uint a] => if h : a < p61 then some (.rankOneUpdate d ⟨a, h⟩) else none
  | .array [.uint 8, .uint len, .uint o] => some (.lookup len o)
  | .array [.uint 9] => some .gateIndex
  | _ => none

theorem decodeOp_encodeOp (op : Op) : decodeOp (encodeOp op) = some op := by
  cases op with
  | const c => rcases c with ⟨c, hc⟩; simp [encodeOp, decodeOp, hc]
  | scale c => rcases c with ⟨c, hc⟩; simp [encodeOp, decodeOp, hc]
  | rankOneUpdate d a => rcases a with ⟨a, ha⟩; simp [encodeOp, decodeOp, ha]
  | varMatVec r c t => cases t <;> rfl
  | _ => rfl

theorem encodeOp_decodeOp {cb : Dcbor.Cbor} {op : Op} (h : decodeOp cb = some op) :
    encodeOp op = cb := by
  unfold decodeOp at h
  split at h <;> (try split at h) <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h <;> rfl

def encodeSort : WSort → Dcbor.Cbor
  | .field => .uint 0
  | .index => .uint 1

def decodeSort : Dcbor.Cbor → Option WSort
  | .uint 0 => some .field
  | .uint 1 => some .index
  | _ => none

theorem decodeSort_encodeSort (s : WSort) : decodeSort (encodeSort s) = some s := by
  cases s <;> rfl

theorem encodeSort_decodeSort {cb : Dcbor.Cbor} {s : WSort} (h : decodeSort cb = some s) :
    encodeSort s = cb := by
  unfold decodeSort at h
  split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h <;> rfl

def encodeFp (c : Fp61) : Dcbor.Cbor := .uint c.val

def decodeFp : Dcbor.Cbor → Option Fp61
  | .uint c => if h : c < p61 then some ⟨c, h⟩ else none
  | _ => none

theorem decodeFp_encodeFp (c : Fp61) : decodeFp (encodeFp c) = some c := by
  rcases c with ⟨c, hc⟩; simp [encodeFp, decodeFp, hc]

theorem encodeFp_decodeFp {cb : Dcbor.Cbor} {c : Fp61} (h : decodeFp cb = some c) :
    encodeFp c = cb := by
  unfold decodeFp at h
  split at h
  · split at h
    · simp only [Option.some.injEq] at h; subst h; rfl
    · cases h
  · cases h

def encodeHg (g : Hg) : Dcbor.Cbor :=
  .map [(hText "ops", .array (g.ops.map encodeOp)),
        (hText "wires", .array (g.wires.map encodeSort)),
        (hText "inputs", .array (Dsig.Ir.encodeNatList g.inputs)),
        (hText "params", .array (g.params.map encodeFp)),
        (hText "outputs", .array (Dsig.Ir.encodeNatList g.outputs)),
        (hText "s_wires", .array (Dsig.Ir.encodeNatList g.sWires)),
        (hText "t_wires", .array (Dsig.Ir.encodeNatList g.tWires)),
        (hText "version", .uint 1),
        (hText "s_offsets", .array (Dsig.Ir.encodeNatList g.sOffsets)),
        (hText "t_offsets", .array (Dsig.Ir.encodeNatList g.tOffsets))]

def decodeHg : Dcbor.Cbor → Option Hg
  | .map [(k1, .array ops), (k2, .array ws), (k3, .array ins), (k4, .array ps), (k5, .array outs),
          (k6, .array sw), (k7, .array tw), (k8, .uint 1), (k9, .array so), (k10, .array to)] =>
    if hTextEq k1 (hText "ops") && hTextEq k2 (hText "wires") && hTextEq k3 (hText "inputs") &&
       hTextEq k4 (hText "params") && hTextEq k5 (hText "outputs") && hTextEq k6 (hText "s_wires") &&
       hTextEq k7 (hText "t_wires") && hTextEq k8 (hText "version") &&
       hTextEq k9 (hText "s_offsets") && hTextEq k10 (hText "t_offsets") then
      match Dsig.Ir.mapListOpt decodeOp ops, Dsig.Ir.mapListOpt decodeSort ws,
            Dsig.Ir.decodeNatList ins, Dsig.Ir.mapListOpt decodeFp ps, Dsig.Ir.decodeNatList outs,
            Dsig.Ir.decodeNatList sw, Dsig.Ir.decodeNatList tw, Dsig.Ir.decodeNatList so,
            Dsig.Ir.decodeNatList to with
      | some ops, some ws, some ins, some ps, some outs, some sw, some tw, some so, some to =>
        some ⟨ws, ops, so, sw, to, tw, ins, outs, ps⟩
      | _, _, _, _, _, _, _, _, _ => none
    else none
  | _ => none

theorem decodeHg_encodeHg (g : Hg) : decodeHg (encodeHg g) = some g := by
  rcases g with ⟨ws, ops, so, sw, to, tw, ins, outs, ps⟩
  have h1 : hTextEq (hText "ops") (hText "ops") = true := by decide
  have h2 : hTextEq (hText "wires") (hText "wires") = true := by decide
  have h3 : hTextEq (hText "inputs") (hText "inputs") = true := by decide
  have h4 : hTextEq (hText "params") (hText "params") = true := by decide
  have h5 : hTextEq (hText "outputs") (hText "outputs") = true := by decide
  have h6 : hTextEq (hText "s_wires") (hText "s_wires") = true := by decide
  have h7 : hTextEq (hText "t_wires") (hText "t_wires") = true := by decide
  have h8 : hTextEq (hText "version") (hText "version") = true := by decide
  have h9 : hTextEq (hText "s_offsets") (hText "s_offsets") = true := by decide
  have h10 : hTextEq (hText "t_offsets") (hText "t_offsets") = true := by decide
  simp [encodeHg, decodeHg, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    Dsig.Ir.decodeNatList_encodeNatList,
    Dsig.Ir.mapListOpt_map_id encodeOp decodeOp decodeOp_encodeOp,
    Dsig.Ir.mapListOpt_map_id encodeSort decodeSort decodeSort_encodeSort,
    Dsig.Ir.mapListOpt_map_id encodeFp decodeFp decodeFp_encodeFp]

theorem encodeHg_decodeHg {cb : Dcbor.Cbor} {g : Hg} (h : decodeHg cb = some g) : encodeHg g = cb := by
  unfold decodeHg at h
  split at h
  · rename_i k1 ops k2 ws k3 ins k4 ps k5 outs k6 sw k7 tw k8 k9 so k10 to
    split at h <;> rename_i hk
    · simp only [Bool.and_eq_true, hTextEq_iff] at hk
      rcases hk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      cases hops : Dsig.Ir.mapListOpt decodeOp ops <;>
        cases hws : Dsig.Ir.mapListOpt decodeSort ws <;>
        cases hins : Dsig.Ir.decodeNatList ins <;>
        cases hps : Dsig.Ir.mapListOpt decodeFp ps <;>
        cases houts : Dsig.Ir.decodeNatList outs <;>
        cases hsw : Dsig.Ir.decodeNatList sw <;>
        cases htw : Dsig.Ir.decodeNatList tw <;>
        cases hso : Dsig.Ir.decodeNatList so <;>
        cases hto : Dsig.Ir.decodeNatList to <;>
        simp only [hops, hws, hins, hps, houts, hsw, htw, hso, hto, reduceCtorEq] at h
      simp only [Option.some.injEq] at h
      subst h
      simp [encodeHg, Dsig.Ir.encodeNatList_decodeNatList hins, Dsig.Ir.encodeNatList_decodeNatList houts,
        Dsig.Ir.encodeNatList_decodeNatList hsw, Dsig.Ir.encodeNatList_decodeNatList htw,
        Dsig.Ir.encodeNatList_decodeNatList hso, Dsig.Ir.encodeNatList_decodeNatList hto,
        Dsig.Ir.map_eq_of_mapListOpt encodeOp decodeOp @encodeOp_decodeOp hops,
        Dsig.Ir.map_eq_of_mapListOpt encodeSort decodeSort @encodeSort_decodeSort hws,
        Dsig.Ir.map_eq_of_mapListOpt encodeFp decodeFp @encodeFp_decodeFp hps]
    · cases h
  · cases h

def encodeHgBytes (g : Hg) : List UInt8 := Dcbor.enc (encodeHg g)

def decodeHgBytes (bs : List UInt8) : Option Hg := (Dcbor.decode bs).bind decodeHg

def hgCborBytesAndPin (g : Hg) : ByteArray × String :=
  let byteList := encodeHgBytes g
  (ByteArray.mk byteList.toArray, byteListToHexLower (turboShake256List byteList pinDomain 32))

theorem decodeHgBytes_encodeHgBytes (g : Hg) (hWF : Dcbor.WF (encodeHg g) = true) :
    decodeHgBytes (encodeHgBytes g) = some g := by
  unfold decodeHgBytes encodeHgBytes
  rw [Dcbor.decode_encode (encodeHg g) hWF, Option.bind_some]
  exact decodeHg_encodeHg g

/-- A decodable byte string is the canonical encoding of what it decodes to, and that value's
pin is the pin of those bytes. -/
theorem hgCborWire_canonical_pin {bs : List UInt8} {g : Hg} (hDec : decodeHgBytes bs = some g) :
    encodeHgBytes g = bs ∧ Dcbor.WF (encodeHg g) = true ∧
    (hgCborBytesAndPin g).2 = byteListToHexLower (turboShake256List bs pinDomain 32) := by
  unfold decodeHgBytes at hDec
  cases hD : Dcbor.decode bs <;> rw [hD] at hDec
  · cases hDec
  · rename_i cb
    simp only [Option.bind_some] at hDec
    obtain ⟨hEncCb, hWfCb⟩ := Dcbor.encode_decode bs cb hD
    have hEq := encodeHg_decodeHg hDec
    have hEncBytes : encodeHgBytes g = bs := by unfold encodeHgBytes; rwa [hEq]
    exact ⟨hEncBytes, hEq ▸ hWfCb, by simp [hgCborBytesAndPin, hEncBytes]⟩

end Dsig.Hypergraph
