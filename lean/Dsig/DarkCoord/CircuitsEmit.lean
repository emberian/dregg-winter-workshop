import Dsig.DarkCoord.DispatchLocalSound
import Dsig.DarkCoord.Fba

/-! # `Dsig.DarkCoord.CircuitsEmit` — the emitted dark-coord circuits and their known answers

`darkCircuitArtifacts` is what `lake exe dsig-emit` writes for the dark-coord relations other than
the clearing tape: one `R1csCircuit` per relation and shape under
`crates/dsig-dark-coord/descriptors/<name>.dsig.cbor`, and the known-answer file
`crates/dsig-dark-coord/tests/kat/dark_circuits.kat.txt`: pins; `sealWordsNat` on sample words
(compared with `poseidon2::hash_u64s`); `headerStateNat` on sample headers (compared with
`poseidon2::header_state`); and the parameter vectors `LocalStmt.params` / `BalanceStmt.params`
of sample statements (compared with the Rust relations' parameter values), the pins of those
statements' instantiated tapes (compared with the Rust loader's instantiation), and the pins of
sample batch-auction tapes (`Fba.batchTape` at two and three orders, compared with the Rust
composition of the three pinned `Fba` templates).
-/

namespace Dsig.DarkCoord.CircuitsEmit

open Dsig.Piop
open Dsig.DarkCoord
open Dsig.DarkCoord.R1csBuilder
open Dsig.Emit

/-- Every emitted circuit: file stem and circuit. The shapes are the ones the Rust relations
    load (`tape_loader::CIRCUITS`). -/
def darkCircuits : List (String × R1csCircuit) :=
  [("dispatch_balance_2", Dispatch.balanceCircuit 2), ("dispatch_local", Dispatch.localCircuit),
   ("fba_head", Fba.headCircuit), ("fba_order", Fba.orderCircuit), ("fba_tail", Fba.tailCircuit)]

def circuitArtifact (name : String) (c : R1csCircuit) : Except String (ByteArray × String) := do
  unless Dcbor.WF (encodeR1csCircuit c) do
    throw s!"non-canonical CBOR in {name}"
  unless decodeR1csCircuitBytes (encodeR1csCircuitBytes c) == some c do
    throw s!"wire decode roundtrip failed in {name}"
  let (bytes, pin) := r1csCircuitCborBytesAndPin c
  if bytes.size > 1 <<< 22 then
    throw s!"{name} exceeds the loader's size limit"
  pure (bytes, pin)

private def csv (xs : List Nat) : String :=
  match xs with
  | [] => ""
  | x :: rest => rest.foldl (fun acc y => acc ++ "," ++ toString y) (toString x)

private def limbPairs (words : List Nat) : List (Nat × Nat) :=
  words.map fun x => (x % 2 ^ 32, x / 2 ^ 32)

/-- Sample seals `(header words, body words)`. -/
def sealCases : List (List Nat × List Nat) :=
  [ ([0x554302, 4, 7, 0], [5, 9, 300, 11, 12, 13, 14]),
    ([0x554302, 2026, 18446744073709551615, 65534],
      [4294967295, 0, 8388607, 18446744073709551615, 1, 2, 3]),
    ([0x46424101, 1, 2, 3], [7, 8, 9, 10, 11, 12]),
    ([0x554301, 0, 0, 0], []) ]

def sealKatLines : List String :=
  sealCases.map fun (hdr, body) =>
    s!"seal {csv hdr} {csv body} {csv ((sealWordsNat (limbPairs hdr) (limbPairs body)).take 6)}"

/-- Sample header states `(header words, body length)`, compared with `poseidon2::header_state`. -/
def stateCases : List (List Nat × Nat) :=
  [([0x554301, 4, 7, 1], 5), ([0x554302, 2026, 18446744073709551615, 65534], 7), ([0x46424101, 1, 2, 3], 6)]

def stateKatLines : List String :=
  stateCases.map fun (hdr, len) => s!"hstate {csv hdr} {len} {csv (headerStateNat (limbPairs hdr) len)}"

private def intCsv (xs : List Int) : String :=
  match xs with
  | [] => ""
  | x :: rest => rest.foldl (fun acc y => acc ++ "," ++ toString y) (toString x)

/-- A sample local statement: epoch words `[4, 7]`, slot `1`, prices, digest limbs. -/
def localSample : Dispatch.LocalStmt :=
  { epoch := [4, 0, 7, 0], slot := 1,
    price := fun t bus => ([[3, -4], [-12, 4], [9, 7]].getD t []).getD bus 0,
    plant := [1, 2, 3, 4, 5, 6], port := [7, 8, 9, 10, 11, 12] }

/-- A sample two-provider balance statement: epoch words `[2026, 2^64 - 1]`, demand, a negative
    gap cap, digest limbs. -/
def balanceSample : Dispatch.BalanceStmt :=
  { epoch := [2026, 0, 4294967295, 4294967295], demand := [1, 0, 0, 1, 1, 0],
    gap := CommRingOps.neg (Fp61.ofNat 5), digests := [[1, 2, 3, 4, 5, 6], [11, 12, 13, 14, 15, 16]] }

def paramKatLines : List String :=
  [s!"params dispatch_local 4,7 1 {intCsv ((List.range 6).map fun k => localSample.price (k / 2) (k % 2))} " ++
     s!"{csv localSample.plant} {csv localSample.port} {csv (localSample.params.map Fp61.val)}",
   s!"params dispatch_balance_2 2026,18446744073709551615 {csv balanceSample.demand} -5 " ++
     s!"{csv balanceSample.digests.flatten} {csv ((balanceSample.params 2).map Fp61.val)}"]

/-- Pins of the sample statements' instantiated tapes (`R1csSubst.instTape`), compared with the
    Rust loader's `instantiate` re-encoded. -/
def instKatLines : List String :=
  [s!"inst dispatch_local {(r1csTapeCborBytesAndPin (instTape localSample.params Dispatch.localCircuit.tape)).2}",
   s!"inst dispatch_balance_2 {(r1csTapeCborBytesAndPin (instTape (balanceSample.params 2) (Dispatch.balanceCircuit 2).tape)).2}"]

/-- Sample batch statements `(epoch, tick, volume, notes, digests)`: two orders at a positive
    volume and three at none. -/
def fbaCases : List (List Nat × Nat × Nat × List Nat × List (List Nat)) :=
  [([7, 9], 3, 5, [0x5a5a5a5a5a5a5a5a, 18446744073709551615], [[1, 2, 3, 4, 5, 6], [7, 8, 9, 10, 11, 12]]),
   ([2026, 18446744073709551615], 64, 0, [0, 1, 0x123456789abcdef0],
     [[11, 12, 13, 14, 15, 16], [21, 22, 23, 24, 25, 26], [31, 32, 33, 34, 35, 36]])]

def fbaStmt (epoch : List Nat) (tick volume : Nat) (notes : List Nat) (digests : List (List Nat)) :
    Fba.FbaStmt :=
  { orders := (notes.zip digests).zipIdx.map fun ((note, dg), slot) =>
      { state := headerStateNat (limbPairs ([Fba.orderTag] ++ epoch ++ [slot])) 6, digest := dg, note := note }
    tick := tick, volume := volume }

/-- Pins of the sample batch tapes (`Fba.batchTape`), compared with the Rust composition of the
    three pinned templates. -/
def fbaKatLines : List String :=
  fbaCases.map fun (epoch, tick, volume, notes, digests) =>
    s!"fba {notes.length} {csv epoch} {tick} {volume} {csv notes} {csv digests.flatten} " ++
      s!"{(r1csTapeCborBytesAndPin (Fba.batchTape (fbaStmt epoch tick volume notes digests))).2}"

/-- Files (relative to `crates/dsig-dark-coord`) with contents, and report lines. -/
def darkCircuitArtifacts :
    Except String (List (System.FilePath × ByteArray) × List String) := do
  let mut files : List (System.FilePath × ByteArray) := []
  let mut report : List String := []
  let mut pins : List String := []
  for (name, c) in darkCircuits do
    let (bytes, pin) ← circuitArtifact name c
    files := files ++ [(System.FilePath.mk "descriptors" / s!"{name}.dsig.cbor", bytes)]
    report := report ++ [s!"{name}\tcbor_bytes={bytes.size}\tcbor_pin={pin}"]
    pins := pins ++ [s!"pin {name} {bytes.size} {pin}"]
  let kat := ["# Lean-computed known-answer vectors (written by `lake exe dsig-emit`; do not edit)."] ++
    pins ++ sealKatLines ++ stateKatLines ++ paramKatLines ++ instKatLines ++ fbaKatLines
  files := files ++ [(System.FilePath.mk "tests" / "kat" / "dark_circuits.kat.txt",
    (String.join (kat.map (· ++ "\n"))).toUTF8)]
  pure (files, report)

end Dsig.DarkCoord.CircuitsEmit
