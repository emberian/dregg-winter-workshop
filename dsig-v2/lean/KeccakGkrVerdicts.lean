-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Piop.KeccakGkrReplay

/-! `dsig-gkr-verdicts CASES OUT`

Runs the Lean verifier of the Keccak GKR (`Dsig.Piop.KeccakGkrReplay`) on proofs that `dsig-keccak-gkr` made
(`examples/lean_cases.rs`) and writes each case with its verdict to `OUT`.

`proof NAME BITS CONTEXT STATEMENT PROOF`: the field's bits, the transcript's context, the statement and the proof, in hex. Then
`change N` for each word of the proof with its low bit changed; `change -` is the proof as it is. A verdict is `no`, or `ok` and
the words of the claims in hex. -/

open Dsig.BinField Dsig.Piop.KeccakGkrReplay

def hexVal (c : Char) : Nat := if c.isDigit then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10

def unhex (s : String) : List UInt8 :=
  let rec go : List Char → List UInt8 → List UInt8
    | a :: b :: rest, acc => go rest ((16 * hexVal a + hexVal b).toUInt8 :: acc)
    | _, acc => acc.reverse
  go s.toList []

def wordsOf (bs : List UInt8) : List Nat := (Dsig.Spine.BinPcsVerify.chunks 8 bs).map Dsig.Spine.BinPcsVerify.leNat

def hexWord (n : Nat) : String := String.ofList (Nat.toDigits 16 n)

def verdict (bits : String) (context statement : List UInt8) (proof : List Nat) : IO String := do
  let r ← match bits with
    | "320" => pure (run bin320 context statement proof)
    | "192" => pure (run bin192 context statement proof)
    | _ => throw (IO.userError s!"no field of {bits} bits")
  pure <| match r with
    | none => "no"
    | some ws => " ".intercalate ("ok" :: ws.map hexWord)

def main (args : List String) : IO UInt32 := do
  let [cases, out] := args | IO.eprintln "usage: dsig-gkr-verdicts CASES OUT"; return 2
  let h ← IO.FS.Handle.mk out .write
  let mut current : Option (String × List UInt8 × List UInt8 × List Nat) := none
  for line in (← IO.FS.lines cases) do
    match line.splitOn " ", current with
    | ["proof", _, bits, context, statement, proof], _ =>
      current := some (bits, unhex context, unhex statement, wordsOf (unhex proof))
      h.putStrLn line
    | ["change", w], some (bits, context, statement, proof) =>
      let changed ← match w, w.toNat? with
        | "-", _ => pure proof
        | _, some n => pure (proof.modify n (· ^^^ 1))
        | _, none => throw (IO.userError s!"not a word: {w}")
      let v ← verdict bits context statement changed
      h.putStrLn s!"change {w} {v}"
      IO.println s!"{w}: {(v.splitOn " ").head!}"
    | _, _ => throw (IO.userError s!"not a case: {line.take 80}")
  return 0
