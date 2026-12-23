import Aikwua.EnvelopeDescriptor
import Aikwua.StateChainSlab

open Dsig.Ir
open Dsig.Emit
open Aikwua.Envelope

/-! `aikwua-emit`

* `aikwua-emit state-chain [--check] OUT`: write `OUT`, the encoding of the word circuit
  `StateChainSlab.stateChainCircuit` (one epoch's transition over 128 private samples and nine
  `TurboSHAKE256` blocks). With `--check` nothing is written and `OUT` must already match byte for
  byte.
* `aikwua-emit envelope [--check] LT OUT`: write `OUT`, the canonical dCBOR of `envDescriptor LT`.
-/

/-- Write `bytes` to `out`, or with `check` compare them with what is there. -/
def place (bytes : ByteArray) (check : Bool) (out : System.FilePath) (line : String) : IO UInt32 := do
  if check then
    if !(← out.pathExists) then
      IO.eprintln s!"MISSING {out}"
      return 1
    if (← IO.FS.readBinFile out).data != bytes.data then
      IO.eprintln s!"DIFFERS {out}"
      return 1
  else
    IO.FS.writeBinFile out bytes
  IO.println s!"OK {out}\t{line}"
  return 0

def emitDescriptor (label : String) (d : CanonicalDescriptor) (check : Bool) (out : System.FilePath) :
    IO UInt32 := do
  match validateDescriptor d with
  | .error e =>
    IO.eprintln s!"descriptor invalid ({label}): {e}"
    return 1
  | .ok () =>
    let (bytes, pin) := descriptorCborBytesAndPin d
    place bytes check out s!"kind={label}\ttables={d.tables.length}\tcbor_bytes={bytes.size}\tpin={pin}"

def emitStateChain (check : Bool) (out : System.FilePath) : IO UInt32 := do
  let c := Aikwua.StateChainSlab.stateChainCircuit
  let bytes := Dsig.Compiler.SlabCircuit.encodeSlabCircuitSlbc c
  place bytes check out s!"kind=state-chain\twords={c.numWords}\tbytes={bytes.size}"

def main (args : List String) : IO UInt32 := do
  let usage := "usage: aikwua-emit (state-chain [--check] OUT | envelope [--check] LT OUT)"
  match args with
  | ["state-chain", "--check", out] => emitStateChain true out
  | ["state-chain", out] => emitStateChain false out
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
