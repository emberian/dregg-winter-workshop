-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.TrjittBatch.StaticWitness

open SolanaLift.TrjittBatch.Emit

private def render (key posted : Bool) (input : ByteArray) : IO ByteArray := do
  if key then return (← IO.ofExcept (compileProgramKey input)).encode
  let run ← IO.ofExcept (SolanaLift.Path.RunDump.Run.parse input)
  let (_,w) ← IO.ofExcept (Static.witness run posted)
  return w.encode

def main (args : List String) : IO Unit := do
  let key := args.head? == some "--key"
  let posted := args.head? == some "--posted"
  let args := if key || posted then args.drop 1 else args
  match args with
  | ["--stdio"] =>
    let stdin ← IO.getStdin
    let mut bytes := ByteArray.empty
    repeat
      let part ← stdin.read 65536
      if part.isEmpty then break
      bytes := bytes ++ part
    (← IO.getStdout).write (← render key posted bytes)
  | [src,dst] =>
    IO.FS.writeBinFile dst (← render key posted (← IO.FS.readBinFile src))
  | _ => throw (IO.userError "usage: solana-trjitt-batch [--key | --posted] (INPUT OUTPUT | --stdio)")
