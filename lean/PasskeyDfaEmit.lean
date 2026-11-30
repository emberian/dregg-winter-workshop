import PanZk.Passkey.ClientDataDfaDescriptor

open Dsig.Ir
open Dsig.Emit
open PanZk.Passkey.ClientDataDfa

/-! `panzk-passkey-dfa-emit`

* `panzk-passkey-dfa-emit cdj-dfa [--check] LT OUT`: write `OUT`, the canonical dCBOR of
  `cdjDescriptor LT` (`compileDfaRoutingDescriptor cdjDfa LT 16`), whose step table has `2^LT`
  rows: one per byte of the clientDataJSON and of its zero padding. With `--check` nothing is
  written and the file must already hold exactly those bytes. Prints the automaton's state and
  transition counts, the delta table's rows, the byte count and the pin.

`cdjDescriptor_sound` says what a satisfying assignment of the descriptor proves. -/

def emitDfa (check : Bool) (lt : Nat) (out : System.FilePath) : IO UInt32 := do
  let d := cdjDescriptor lt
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
    IO.println s!"OK {out}\tstates={cdjDfa.numStates}\talphabet={cdjDfa.alphabetSize}\ttransitions={cdjDfa.numStates * cdjDfa.alphabetSize}\tdelta_rows={1 <<< cdjLogDelta}\ttrace_rows={1 <<< lt}\tcbor_bytes={bytes.size}\tpin={pin}"
    return 0

def main (args : List String) : IO UInt32 := do
  let usage := "usage: panzk-passkey-dfa-emit cdj-dfa [--check] LT OUT"
  let (check, rest) := match args with
    | "cdj-dfa" :: "--check" :: r => (true, r)
    | "cdj-dfa" :: r => (false, r)
    | r => (false, "?" :: r)
  match rest with
  | [lt, out] =>
    match lt.toNat? with
    | some lt =>
      if lt ≤ 20 then emitDfa check lt out
      else IO.eprintln "LT must be at most 20"; return 2
    | none => IO.eprintln usage; return 2
  | _ => IO.eprintln usage; return 2
