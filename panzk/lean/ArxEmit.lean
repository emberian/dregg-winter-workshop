import PanZk.Solana.Blake3Arx

/-! `lake exe panzk-arx-emit <dir>`: writes `blake3_compress.arxp`, the `ARXP` encoding of
`PanZk.Solana.Blake3Arx.prog` (proved to compute `Blake3.compress` by `Blake3Arx.prog_eval`), which
`dsig_slab::arx` loads, and prints its size and the program's advice words per instance. -/

open Dsig.Compiler.Arx

def main (args : List String) : IO UInt32 := do
  let dir := args.headD "."
  IO.FS.createDirAll dir
  let p := PanZk.Solana.Blake3Arx.prog
  let bytes := encode p
  IO.FS.writeBinFile (dir ++ "/blake3_compress.arxp") bytes
  IO.println s!"blake3_compress.arxp {bytes.size} bytes, {p.inputs} inputs, {p.ops.length} ops, {p.adviceWords} advice words, {p.outputs.length} outputs"
  return 0
