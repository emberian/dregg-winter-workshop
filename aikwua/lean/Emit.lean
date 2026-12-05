import Aikwua.EnvelopeDescriptor
import Aikwua.StateChainDescriptor

open Dsig.Ir
open Dsig.Emit
open Aikwua.Envelope
open Aikwua.StateChain

/-! `aikwua-emit`

* `aikwua-emit state-chain [--check] OUT`: write `OUT`, the canonical dCBOR of
  `stateChainDescriptor` (hiding cumulative state-chain transition over 128 private samples,
  `envDfa demoParams`, and 13 width-16 Poseidon2 permutations). With `--check` nothing is written
  and `OUT` must already match byte for byte.
* `aikwua-emit envelope [--check] LT OUT`: write `OUT`, the canonical dCBOR of `envDescriptor LT`.
-/

def emitDescriptor (label : String) (d : CanonicalDescriptor) (check : Bool) (out : System.FilePath) :
    IO UInt32 := do
  match validateDescriptor d with
  | .error e =>
    IO.eprintln s!"descriptor invalid ({label}): {e}"
    return 1
  | .ok () =>
    let (bytes, pin) := descriptorCborBytesAndPin d
    if check then
      if !(← out.pathExists) then
        IO.eprintln s!"MISSING {out}"
        return 1
      if (← IO.FS.readBinFile out).data != bytes.data then
        IO.eprintln s!"DIFFERS {out}"
        return 1
    else
      IO.FS.writeBinFile out bytes
    IO.println s!"OK {out}\tkind={label}\ttables={d.tables.length}\tcbor_bytes={bytes.size}\tpin={pin}"
    return 0

def main (args : List String) : IO UInt32 := do
  let usage := "usage: aikwua-emit (state-chain [--check] OUT | envelope [--check] LT OUT)"
  match args with
  | ["state-chain", "--check", out] => emitDescriptor "state-chain" stateChainDescriptor true out
  | ["state-chain", out] => emitDescriptor "state-chain" stateChainDescriptor false out
  | ["envelope", "--check", lt, out] =>
    match lt.toNat? with
    | some lt =>
      if lt ≤ 20 then emitDescriptor s!"envelope-{lt}" (envDescriptor lt) true out
      else IO.eprintln "LT must be at most 20"; return 2
    | none => IO.eprintln usage; return 2
  | ["envelope", lt, out] =>
    match lt.toNat? with
    | some lt =>
      if lt ≤ 20 then emitDescriptor s!"envelope-{lt}" (envDescriptor lt) false out
      else IO.eprintln "LT must be at most 20"; return 2
    | none => IO.eprintln usage; return 2
  | _ => IO.eprintln usage; return 2
