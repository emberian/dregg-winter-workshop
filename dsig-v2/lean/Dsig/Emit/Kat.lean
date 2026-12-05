import Dsig.Emit.Relations
import Dsig.DarkCoord.ClearingR1csEmit
import Dsig.Emit.GuardrailDescriptor

/-! # `Dsig.Emit.Kat` — Cross-Language Known-Answer Vectors

Every value in the emitted KAT files is *computed by the Lean definitions the theorems are about*
(`Fp61`, `turboShake256List`, `Dcbor.enc` / `Dcbor.decode`, `checkSatBool`, `completeR1csWitness`,
`evalR1csTape`). The Rust crates recompute each line with their own implementations and compare,
so a divergence between the proved model and the executed code fails a test.

The files are line-oriented ASCII: one record per line, fields separated by a single space,
lists separated by `,`. Lines starting with `#` are comments.

* `fp61 a b add sub mul neg_a inv_a` — field operations on canonical representatives.
* `fp61_reduce n r` — `Fp61.ofNat n = r` for 64-bit `n`.
* `tshake domain out_len msg_hex digest_hex` — `TurboSHAKE256`.
* `dcbor_enc hex tokens…` — `Dcbor.enc` of the value spelled by the prefix tokens
  (`u<n>`, `n<n>`, `b<hex>`, `t<hex>`, `a<len>`, `m<len>`).
* `dcbor_dec hex ok|none` — whether `Dcbor.decode` accepts the bytes.
* `pin name byte_len hex` — the `0x21` pin of an emitted descriptor.
* `sat descriptor case 0|1`, followed by `col pub|wit table column values` lines and `end` —
  `checkSatBool` on that assignment.
* `r1cs case 0|1 num_ticks clear_tick clear_vol orders`, followed by `base values`,
  `wires values` and `end` — `buildClearingBaseWitness`, `completeR1csWitness`, `evalR1csTape`.
* `poseidon2_rc values` — `Guardrail.roundConstants`, the width-16 `Poseidon2` round constants
  in application order.
* `poseidon2_perm input output` — `Guardrail.permuteNat` on a 16-limb input.
-/
namespace Dsig.Emit.Kat

open Dsig.Piop
open Dsig.Ir
open Dsig.Emit
open Dsig.DarkCoord

set_option autoImplicit false

private def joinWith (sep : String) : List String → String
  | [] => ""
  | [x] => x
  | x :: xs => x ++ sep ++ joinWith sep xs

private def fpCsv (vs : List Fp61) : String :=
  joinWith "," (vs.map fun v => toString v.val)

/-! ## `Fp61` -/

def fpSamples : List Nat :=
  [0, 1, 2, 3, 65536, 1 <<< 32, (1 <<< 54) - 1, 1 <<< 54, (1 <<< 60) + 12345,
   1234567890123456789, p61 - 2, p61 - 1]

def fpLines : List String :=
  fpSamples.flatMap fun a => fpSamples.map fun b =>
    let x := Fp61.ofNat a
    let y := Fp61.ofNat b
    s!"fp61 {x.val} {y.val} {(CommRingOps.add x y).val} {(CommRingOps.sub x y).val} \
       {(CommRingOps.mul x y).val} {(CommRingOps.neg x).val} {(Fp61.inv x).val}"

def fpReduceSamples : List Nat :=
  [p61, p61 + 1, 2 * p61 - 1, 2 * p61, 1 <<< 61, (1 <<< 62) + 7, 1 <<< 63,
   (1 <<< 64) - 1, 0xDEADBEEFCAFEBABE]

def fpReduceLines : List String :=
  fpReduceSamples.map fun n => s!"fp61_reduce {n} {(Fp61.ofNat n).val}"

/-! ## `TurboSHAKE256` -/

def patternBytes (len : Nat) : List UInt8 :=
  (List.range len).map fun i => UInt8.ofNat (i % 251)

def tshakeCases : List (UInt8 × Nat × List UInt8) :=
  let lens := [0, 1, 17, 135, 136, 137, 271, 272, 273, 1000]
  (lens.map fun l => ((0x1F : UInt8), 32, patternBytes l)) ++
  (lens.map fun l => (pinDomain, 32, patternBytes l)) ++
  [((0x01 : UInt8), 64, patternBytes 5), ((0x7F : UInt8), 136, patternBytes 136),
   (pinDomain, 137, patternBytes 3), ((0x06 : UInt8), 300, patternBytes 400)]

def tshakeLines : List String :=
  tshakeCases.map fun (dom, outLen, msg) =>
    let msgHex := byteListToHexLower msg
    s!"tshake {dom.toNat} {outLen} {if msgHex.isEmpty then "-" else msgHex} \
       {byteListToHexLower (turboShake256List msg dom outLen)}"

/-! ## Deterministic CBOR -/

mutual
def cborTokens : Dcbor.Cbor → String
  | .uint n => s!"u{n}"
  | .nint n => s!"n{n}"
  | .bytes b => "b" ++ byteListToHexLower b
  | .text b => "t" ++ byteListToHexLower b
  | .array xs => s!"a{xs.length}" ++ cborTokensL xs
  | .map kvs => s!"m{kvs.length}" ++ cborTokensM kvs
def cborTokensL : List Dcbor.Cbor → String
  | [] => ""
  | x :: xs => " " ++ cborTokens x ++ cborTokensL xs
def cborTokensM : List (Dcbor.Cbor × Dcbor.Cbor) → String
  | [] => ""
  | (k, v) :: r => " " ++ cborTokens k ++ " " ++ cborTokens v ++ cborTokensM r
end

private def txt (s : String) : Dcbor.Cbor := .text s.toByteArray.data.toList

def cborSamples : List Dcbor.Cbor :=
  [ .uint 0, .uint 23, .uint 24, .uint 255, .uint 256, .uint 65535, .uint 65536,
    .uint 4294967295, .uint 4294967296, .uint 18446744073709551615,
    .nint 0, .nint 999, .nint 18446744073709551615,
    .bytes [], .bytes [0, 255, 16], txt "", txt "dsig", .bytes (patternBytes 24),
    .array [], .array [.uint 1, .array [.uint 2, txt "x"], .bytes [7]],
    .map [],
    Dcbor.mkCanonicalMap [(txt "terms", .array []), (txt "c0", .uint 5), (txt "b", .nint 3),
      (txt "a", .map []), (.uint 10, .uint 1), (.bytes [1], .uint 2)],
    .array [.array [.array [.array [.array [.array [.array [.array [.uint 1]]]]]]]] ]

def cborEncLines : List String :=
  (cborSamples.filter Dcbor.WF).map fun v =>
    s!"dcbor_enc {byteListToHexLower (Dcbor.enc v)} {cborTokens v}"

/-- Byte strings on both sides of the canonicality boundary. -/
def cborDecodeSamples : List (List UInt8) :=
  [ [0x00], [0x17], [0x18, 0x18], [0x18, 0x17], [0x19, 0x00, 0xff], [0x19, 0x01, 0x00],
    [0x1a, 0x00, 0x00, 0xff, 0xff], [0x1a, 0x00, 0x01, 0x00, 0x00],
    [0x1b, 0, 0, 0, 0, 0xff, 0xff, 0xff, 0xff], [0x1b, 0, 0, 0, 1, 0, 0, 0, 0],
    [0x20], [0x38, 0x17], [0x38, 0x18],
    [0x40], [0x41], [0x42, 0x01, 0x02], [0x58, 0x01, 0x00],
    [0x60], [0x61, 0x61], [0x61, 0xff], [0x62, 0xc3, 0xa9], [0x62, 0xc3],
    [0x80], [0x81, 0x01], [0x82, 0x01], [0x98, 0x01, 0x01], [0x9f, 0x01, 0xff],
    [0xa0], [0xa1, 0x01, 0x02], [0xa1, 0x01],
    [0xa2, 0x61, 0x61, 0x01, 0x61, 0x62, 0x02],
    [0xa2, 0x61, 0x62, 0x01, 0x61, 0x61, 0x02],
    [0xa2, 0x61, 0x61, 0x01, 0x61, 0x61, 0x02],
    [0xa2, 0x62, 0x61, 0x61, 0x01, 0x61, 0x62, 0x02],
    [0xa2, 0x61, 0x62, 0x01, 0x62, 0x61, 0x61, 0x02],
    [0xa2, 0x01, 0x00, 0x61, 0x61, 0x00], [0xa2, 0x61, 0x61, 0x00, 0x01, 0x00],
    [0xc0, 0x00], [0xf4], [0xf5], [0xf6], [0xf7], [0xf9, 0x3c, 0x00],
    [0xfb, 0x3f, 0xf0, 0, 0, 0, 0, 0, 0], [0xff], [], [0x00, 0x00], [0x1c], [0x1f],
    [0x5f, 0x41, 0x00, 0xff], [0x7f, 0x61, 0x61, 0xff], [0xbf, 0xff],
    [0x81, 0x81, 0x81, 0x81, 0x81, 0x81, 0x81, 0x81, 0x00] ]

def cborDecLines : List String :=
  cborDecodeSamples.map fun bs =>
    let hex := byteListToHexLower bs
    s!"dcbor_dec {if hex.isEmpty then "-" else hex} \
       {if (Dcbor.decode bs).isSome then "ok" else "none"}"

/-! ## Descriptor pins -/

def descriptorPinLines : List String :=
  allEmittedDescriptors.map fun (name, d) =>
    let (bytes, pin) := descriptorCborBytesAndPin d
    s!"pin {name} {bytes.size} {pin}"

/-! ## `checkSatBool` -/

def zeroAssign : TableAssignment := fun _ _ _ => Fp61.ofNat 0

/-- `asg` with row `row` of `tbl.col` replaced by `v`. -/
def pokeAssign (asg : TableAssignment) (tbl col : String) (row : Nat) (v : Nat) : TableAssignment :=
  fun t c r => if t == tbl && c == col && r == row then Fp61.ofNat v else asg t c r

def satRecord (dName caseName : String) (d : CanonicalDescriptor)
    (pub wit : TableAssignment) : List String :=
  let finPub := extractFinPublic d pub
  let finWit := extractFinWitness d wit
  let ok := checkSatBool d finPub.toAssign finWit.toAssign
  [s!"sat {dName} {caseName} {if ok then 1 else 0}"] ++
  (finPub.entries.map fun (t, c, vs) => s!"col pub {t} {c} {fpCsv vs}") ++
  (finWit.entries.map fun (t, c, vs) => s!"col wit {t} {c} {fpCsv vs}") ++
  ["end"]

def dfaAcceptedWord : List Nat := [1, 0, 2, 0, 2, 1, 0, 2, 0, 1, 2, 0, 1, 2, 0, 2]
def dfaRejectedWord : List Nat := [1, 0, 2, 0, 2, 1, 0, 2, 0, 1, 2, 0, 1, 2, 0, 3]

def satLines : List String :=
  let dfaHonest (syms : List Nat) := honestDfaWitness routingDfaModel 4 syms
  satRecord "dfa_routing" "accepted_word" dfaRoutingDescriptor
    (dfaPubAssignment dfaAcceptedWord) (dfaHonest dfaAcceptedWord) ++
  satRecord "dfa_routing" "rejected_word" dfaRoutingDescriptor
    (dfaPubAssignment dfaRejectedWord) (dfaHonest dfaRejectedWord) ++
  satRecord "dfa_routing" "forged_state" dfaRoutingDescriptor
    (dfaPubAssignment dfaAcceptedWord)
    (pokeAssign (dfaHonest dfaAcceptedWord) "step" "st" 5 0) ++
  satRecord "dfa_routing" "forged_multiplicity" dfaRoutingDescriptor
    (dfaPubAssignment dfaAcceptedWord)
    (pokeAssign (dfaHonest dfaAcceptedWord) "delta" "m" 0 3) ++
  satRecord "dfa_routing" "witness_for_other_word" dfaRoutingDescriptor
    (dfaPubAssignment dfaRejectedWord) (dfaHonest dfaAcceptedWord) ++
  satRecord "umem_rw" "time_travel" umemRwDescriptor timeTravelUmemPub timeTravelUmemWit ++
  satRecord "umem_rw" "all_zero" umemRwDescriptor zeroAssign zeroAssign ++
  satRecord "kripke_box" "all_zero" kripkeBoxDescriptor zeroAssign zeroAssign ++
  satRecord "kripke_mu" "all_zero" kripkeMuDescriptor zeroAssign zeroAssign ++
  satRecord "detvpa_json" "all_zero" detvpaJsonDescriptor zeroAssign zeroAssign ++
  satRecord "treeaut_bool" "all_zero" treeAutBoolDescriptor zeroAssign zeroAssign

/-- Everything `dsig-piop` checks: field, hash, codec, pins, descriptor satisfaction. -/
def piopKatLines : List String :=
  ["# Lean-computed known-answer vectors (written by `lake exe dsig-emit`; do not edit)."] ++
  fpLines ++ fpReduceLines ++ tshakeLines ++ cborEncLines ++ cborDecLines ++
  descriptorPinLines ++ satLines

/-! ## Clearing `R1csTape` -/

structure ClearingCase where
  name : String
  clearTick : Nat
  clearVol : Nat
  orders : List ClearingOrderWit

def clearingBook : List ClearingOrderWit :=
  [⟨true, 20, 7, 7⟩, ⟨true, 12, 10, 8⟩, ⟨true, 5, 9, 0⟩, ⟨true, 0, 0, 0⟩,
   ⟨false, 4, 6, 6⟩, ⟨false, 12, 9, 9⟩, ⟨false, 30, 11, 0⟩, ⟨false, 40, 3, 0⟩]

private def setFill (os : List ClearingOrderWit) (idx fill : Nat) : List ClearingOrderWit :=
  os.mapIdx fun i o => if i == idx then { o with fill := fill } else o

def clearingCases : List ClearingCase :=
  [ ⟨"honest", 12, 15, clearingBook⟩,
    ⟨"marginal_cross_left_unfilled", 12, 13, setFill (setFill clearingBook 1 6) 5 7⟩,
    ⟨"out_of_money_buy_filled", 12, 15, setFill (setFill clearingBook 1 7) 2 1⟩,
    ⟨"in_money_sell_underfilled", 12, 15, setFill clearingBook 4 5⟩,
    ⟨"volume_overstated", 12, 16, clearingBook⟩,
    ⟨"volume_understated", 12, 14, clearingBook⟩,
    ⟨"wrong_clearing_tick", 13, 15, clearingBook⟩,
    ⟨"empty_book", 0, 0, (List.range 8).map fun i => ⟨i < 4, 0, 0, 0⟩⟩,
    ⟨"no_cross", 10, 0,
      [⟨true, 3, 5, 0⟩, ⟨true, 4, 5, 0⟩, ⟨true, 5, 5, 0⟩, ⟨true, 6, 5, 0⟩,
       ⟨false, 20, 5, 0⟩, ⟨false, 21, 5, 0⟩, ⟨false, 22, 5, 0⟩, ⟨false, 63, 65535, 0⟩]⟩ ]

def r1csRecord (tape : R1csTape) (c : ClearingCase) : List String :=
  let base := buildClearingBaseWitness tape.numTicks c.clearTick c.clearVol c.orders
  let wFn := completeR1csWitness tape base
  let wires := ((List.range tape.numWires).map wFn).toArray
  let ok := evalR1csTape tape (fun k => wires.getD k (Fp61.ofNat 0))
  let ordersTxt := joinWith ";" (c.orders.map fun o =>
    s!"{if o.isBuy then 1 else 0}:{o.tick}:{o.qty}:{o.fill}")
  [s!"r1cs {c.name} {if ok then 1 else 0} {tape.numTicks} {c.clearTick} {c.clearVol} {ordersTxt}",
   s!"base {fpCsv base}", s!"wires {fpCsv wires.toList}", "end"]

/-- Permutation inputs: the shared known answer, zero, all-`(p - 1)`, and a spread of large
    residues. -/
def poseidon2Inputs : List (List Nat) :=
  [ Guardrail.permuteKatInput,
    List.replicate 16 0,
    List.replicate 16 (Dsig.Piop.p61 - 1),
    (List.range 16).map fun i => (i + 1) * 142857142857142857 % Dsig.Piop.p61 ]

private def natCsv (xs : List Nat) : String := joinWith "," (xs.map toString)

def poseidon2KatLines : List String :=
  s!"poseidon2_rc {natCsv Guardrail.roundConstants}" ::
  poseidon2Inputs.map fun s => s!"poseidon2_perm {natCsv s} {natCsv (Guardrail.permuteNat s)}"

def clearingKatLines : List String :=
  let tape := emittedClearingR1csTape
  let (bytes, pin) := r1csTapeCborBytesAndPin tape
  ["# Lean-computed known-answer vectors (written by `lake exe dsig-emit`; do not edit).",
   s!"pin clearing_r1cs {bytes.size} {pin}"] ++
  clearingCases.flatMap (r1csRecord tape) ++ poseidon2KatLines

def renderLines (ls : List String) : String :=
  String.join (ls.map fun l => l ++ "\n")

end Dsig.Emit.Kat
