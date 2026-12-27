-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.TrjittBatch.Fused

private def render (input : ByteArray) : IO ByteArray := do
  let run ← IO.ofExcept (SolanaLift.Path.RunDump.Run.parse input)
  let (w,s) ← IO.ofExcept (SolanaLift.TrjittBatch.Emit.compile run)
  let bytes := w.encode
  if w.key.isEmpty || bytes.isEmpty then throw (IO.userError "invalid encoded schedule")
  IO.eprintln s!"steps={run.steps} residual={s.residual} wires={s.ws.size} muls={s.muls.length} ram={s.ops.size} forwarded={s.forwarded} guarded={s.guarded} cold={s.cold} summaries={s.summaries}"
  return bytes

def main (args : List String) : IO Unit := do
  match args with
  | ["--stdio"] =>
    let stdin ← IO.getStdin
    let mut bytes := ByteArray.empty
    repeat
      let part ← stdin.read 65536
      if part.isEmpty then break
      bytes := bytes ++ part
    (← IO.getStdout).write (← render bytes)
  | [runPath, witPath] =>
    IO.ofExcept SolanaLift.TrjittBatch.Emit.mutantTests
    IO.FS.writeBinFile witPath (← render (← IO.FS.readBinFile runPath))
  | _ => throw (IO.userError "usage: solana-trjitt-batch RUN WIT | --stdio")
