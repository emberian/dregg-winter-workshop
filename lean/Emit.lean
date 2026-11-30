import Aikwua.EnvelopeDescriptor

open Dsig.Ir
open Dsig.Emit
open Aikwua.Envelope

/-! `aikwua-emit`

* `aikwua-emit envelope [--check] LT OUT`: write `OUT`, the canonical dCBOR of `envDescriptor LT`,
  whose step table has `2^LT` rows: one per byte of the encoded batch and of its zero padding.
  With `--check` nothing is written and the file must already hold exactly those bytes. Prints
  the automaton's state count, the delta table's rows, the byte count and the pin
  (`descriptorCborBytesAndPin`: a domain-separated TurboSHAKE256 of the bytes, which dsig-piop's
  loader recomputes and compares).

`envDescriptor_sound` says what a satisfying assignment of the descriptor proves. -/

def emitEnvelope (check : Bool) (lt : Nat) (out : System.FilePath) : IO UInt32 := do
  let d := envDescriptor lt
  match validateDescriptor d with
  | .error e =>
    IO.eprintln s!"descriptor invalid: {e}"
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
    let A := envDfa demoParams
    IO.println s!"OK {out}\tstates={A.numStates}\talphabet={A.alphabetSize}\tdelta_rows={1 <<< envLogDelta}\ttrace_rows={1 <<< lt}\tcbor_bytes={bytes.size}\tpin={pin}"
    return 0

def main (args : List String) : IO UInt32 := do
  let usage := "usage: aikwua-emit envelope [--check] LT OUT"
  let (check, rest) := match args with
    | "envelope" :: "--check" :: r => (true, r)
    | "envelope" :: r => (false, r)
    | r => (false, "?" :: r)
  match rest with
  | [lt, out] =>
    match lt.toNat? with
    | some lt =>
      if lt ≤ 20 then emitEnvelope check lt out
      else IO.eprintln "LT must be at most 20"; return 2
    | none => IO.eprintln usage; return 2
  | _ => IO.eprintln usage; return 2
