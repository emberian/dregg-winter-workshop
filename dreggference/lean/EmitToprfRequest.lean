-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.ToprfRequestCircuit

open Dreggference.ToprfRequest
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabCall

/- The theorem toprfRequestCircuit_sound covers the original request.
   Issuance.circ reuses its arithmetic rows. The additional grammar,
   projection and rounding wiring is tested, with no end-to-end Lean
   soundness theorem for this extended relation. -/
namespace Issuance
open Dsig.Compiler.SlabDsl Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabHashBank Dsig.Compiler.SlabKeccak

/- Extend the v4 request equation with 256 more rows:
    <pk,r>[i] + shifted[i] + 2^64 (carry[i]-128) = sum_i + 2^62 (mod RHS word)
   with the RHS reduced to a word *before* lifting. The last 256 codes are zero.
   The Fiat-Shamir challenge binds the original commitment (including those
   carries) AND every shifted word. Only their top bits feed the locator.
   No extra hash-to-ring output is used as a constraint on a shifted word. -/
def d := 3072
def n := d + 256
def extra := numW n
def tagAt := extra
def scopeAt := extra + 4
def lenAt := extra + 8
def ch (i : Nat) := lenAt + 1 + i
def cmp (i j : Nat) := ch 63 + i * 7 + j
def guardAt (i j : Nat) := cmp 63 0 + i * 2 + j
def bank := guardAt 256 0
def u (i : Nat) := win n (d + i) 6
def eq := SlabAndRow.eqLin
def lit (x : Nat) := SlabLin.const (BitVec.ofNat 64 x)
def minus (x : Nat) := lit (2^64 - x)
def cuts := [1,45,46,48,58,97,123]
def active (i : Nat) := if i < 63 then sr63 (cmp i 0) else SlabLin.zero
def dash (i : Nat) := (sr63 (cmp i 1)).xor (sr63 (cmp i 2))
def cmpRows := (List.range 63).flatMap fun i => cuts.zipIdx.map fun ⟨k,j⟩ =>
  carryRow (.word (ch i)) (minus k) .zero (cmp i j)

-- The prefix of nonzero bytes has length 3..63. Comparison bits are the
-- carry-outs of x + (2^64 - cut), i.e. unsigned x ≥ cut.
def grammar : List SlabAndRow := [
  eq (active 2) (lit 1), eq (dash 0) .zero,
  eq (.word lenAt) ⟨0#64, (List.range 63).flatMap fun i =>
    -- XOR the differences of consecutive lengths over the active prefix.
    ((List.range 6).filter fun b => (i ^^^ (i+1)).testBit b).map fun b =>
      (cmp i 0, .rsm ⟨63 - b, by omega⟩ 0 ⟨6, ⟨b % 64, by omega⟩, 0⟩)⟩
  ] ++ (List.range 63).flatMap fun i =>
    [eq (active i) (((dash i).xor ((sr63 (cmp i 3)).xor (sr63 (cmp i 4)))).xor
      ((sr63 (cmp i 5)).xor (sr63 (cmp i 6)))),
     ⟨active i, active (i+1), active (i+1)⟩,
     ⟨dash i, active (i+1), dash i⟩]

-- Reject within 2^34 of either rounding boundary (above the maximum v4
-- noise radius for every supported committee).
def low (i : Nat) : SlabLin := .shift (u i) (.rsm 0 0 ⟨6,0,62⟩)
def guardRows := (List.range 256).flatMap fun i =>
  [carryRow (low i) (minus (2^34)) .zero (guardAt i 0),
   carryRow (low i) (minus (2^63 - 2^34)) .zero (guardAt i 1)]
def guardChecks := (List.range 256).flatMap fun i =>
  [eq (sr63 (guardAt i 0)) (lit 1), eq (sr63 (guardAt i 1)) .zero,
   eq (.word (xiAt n (d + i))) .zero]

def seedMsg : List SlabLin :=
  [lit 0x4652504F54475244, lit 0x34762F444545532F] ++
  ((List.range 4).map fun k => .word (scopeAt+k)) ++
  ((List.range 8).map fun k => ⟨0#64, ((List.range 8).filter fun j => k*8+j < 63).map
    fun j => (ch (k*8+j), shlOp (8*j))⟩) ++ List.replicate 7 .zero ++ [.shift lenAt (.sll 56)]
def bindMsg : List SlabLin :=
  [lit 0x4652504F54475244, lit 0x0034762F54554F2F] ++
  ((List.range 4).map fun k => .word (cSlot n (nC n - 1) + 300 + k)) ++
  ((List.range 256).map fun i => .word (u i))
def tagMsg : List SlabLin :=
  [lit 0x4652504F54475244, lit 0x0034762F4741542F] ++
  ((List.range 4).map fun k => ⟨0#64, (List.range 64).map fun j =>
    (u (64*k+j), .rsm ⟨63-j, by omega⟩ 0 ⟨6, ⟨j%64, by omega⟩, 0⟩)⟩)
def atSlot (s : Nat) := slot bank s
def absorb (s : Nat) (msg : List SlabLin) : List SlabAndRow :=
  (List.range (msg.length / 17 + 1)).flatMap fun m =>
    (List.range 25).map fun j =>
      let k := 17*m+j
      let src := if j < 17 then msg.getD k (if k == msg.length then lit 31 else .zero) else .zero
      let pad := if j == 16 && m == msg.length / 17 then lit (2^63) else .zero
      let prev := if m == 0 then SlabLin.zero else .word (atSlot (s+m-1) + 300+j)
      eq (.word (atSlot (s+m)+j)) (prev.xor (src.xor pad))
def outputs (s first : Nat) := (List.range 4).map fun k => eq (.word (first+k)) (.word (atSlot s + 300 + k))
def baseRows := packRows n ++ cmtRows n ++ zeroRows n ++ finRows n
def rows := baseRows ++ cmpRows ++ guardRows ++ absorb 0 seedMsg ++ absorb 2 bindMsg ++ absorb 18 tagMsg ++
  outputs 1 (seedAt n 0) ++ outputs 17 0 ++ outputs 18 tagAt ++ grammar ++ guardChecks
def pubs := List.range (pubN n) ++ (List.range 8).map (extra + ·)
def circ : SlabCircuit := { circuit n with
  numWords := atSlot 19
  pubIoWords := pubs
  andRows := rows
  blocks := ((blocks n).take 3 ++ (List.range 17).map fun t =>
    { laneBlock n t with count := (d + 16 - t)/17 }) ++ [bankBlock bank 19] }
def inputs := inputWords n ++ (List.range 72).map (extra + ·) ++ (List.range 256).map u
def defs : List Def :=
  ((order n).filter fun z => match z with
    | .bsum dst _ _ _ => dst < win n d 6
    | _ => true) ++
  ((List.range (63*7+512)).map fun i => Def.carry (cmp 0 0+i) (baseRows.length+i)) ++
  ((List.range 19).flatMap fun s =>
    ((List.range 25).map fun j => Def.row (atSlot s+j) (baseRows.length+63*7+512+25*s+j)) ++
    ((List.range 300).map fun r => Def.brow (atSlot s+25+r) 20 s r))
def emit (out : System.FilePath) : IO Unit := do
  let c : Circuit := ⟨circ, []⟩
  unless c.runOkFast (fun _ => none) inputs defs do
    throw (IO.userError "issuance definitions incomplete")
  IO.FS.writeBinFile (out / "toprf_issue_v4.slbc") (encodeSlabCircuitSlbc circ)
  IO.FS.writeBinFile (out / "toprf_issue_v4.slrn") (encodeRun c (inputs.zip (List.range inputs.length)) defs)
  IO.println s!"issuance words={circ.numWords} public={pubs.length} inputs={inputs.length}"
end Issuance

/-- Write `toprf_request_v4.slbc` and `toprf_request_v4.slrn` into the directory given.
The run takes the public words, then `SEED[4]`, `XI[3072]`, `TB[3072]`, and defines every other word. -/
def main (args : List String) : IO Unit := do
  let [out] := args | throw (IO.userError "usage: emit-toprf-request DIR")
  IO.FS.createDirAll out
  Issuance.emit out
  let n := 3072
  let c := toprfRequestCircuit
  let bytes := encodeSlabCircuitSlbc c
  IO.FS.writeBinFile (out / "toprf_request_v4.slbc") bytes
  let templateRows := (c.blocks.map fun b => b.templateAndRows.length).sum
  let blockRows := (c.blocks.map fun b => b.count * b.templateAndRows.length).sum
  IO.println s!"toprf_request_v4 words={c.numWords} public={c.pubIoWords.length} andRows={c.andRows.length} blockRows={blockRows} templateRows={templateRows} mulRows={c.mulRows.length} blocks={c.blocks.map (·.count)} bytes={bytes.size}"
  let circuit : Circuit := ⟨c, []⟩
  let inputs := inputWords n
  let defs := order n
  unless circuit.runOkFast (fun _ => none) inputs defs do
    throw (IO.userError "toprf_request_v4: the order does not define every word")
  let run := encodeRun circuit (inputs.zip (List.range inputs.length)) defs
  IO.FS.writeBinFile (out / "toprf_request_v4.slrn") run
  IO.println s!"toprf_request_v4 inputs={inputs.length} defs={defs.length} runBytes={run.size}"
