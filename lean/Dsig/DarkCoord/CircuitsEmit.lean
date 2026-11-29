import Dsig.DarkCoord.DispatchLocal

/-! # `Dsig.DarkCoord.CircuitsEmit` — the emitted dark-coord circuits and their known answers

`darkCircuitArtifacts` is what `lake exe dsig-emit` writes for the dark-coord relations other than
the clearing tape: one `R1csCircuit` per relation and shape under
`crates/dsig-dark-coord/descriptors/<name>.dsig.cbor`, and the known-answer file
`crates/dsig-dark-coord/tests/kat/dark_circuits.kat.txt` (pins, and `sealWordsNat` on sample
words, which the Rust test compares with `poseidon2::hash_u64s`).
-/

namespace Dsig.DarkCoord.CircuitsEmit

open Dsig.Piop
open Dsig.DarkCoord
open Dsig.DarkCoord.R1csBuilder
open Dsig.Emit

/-- Every emitted circuit: file stem and circuit. The shapes are the ones the Rust relations
    load (`tape_loader::CIRCUITS`). -/
def darkCircuits : List (String × R1csCircuit) :=
  [("dispatch_balance_2", Dispatch.balanceCircuit 2), ("dispatch_local", Dispatch.localCircuit)]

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
    pins ++ sealKatLines
  files := files ++ [(System.FilePath.mk "tests" / "kat" / "dark_circuits.kat.txt",
    (String.join (kat.map (· ++ "\n"))).toUTF8)]
  pure (files, report)

end Dsig.DarkCoord.CircuitsEmit
