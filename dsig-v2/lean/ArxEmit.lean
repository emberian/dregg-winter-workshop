import Dsig.Curves.Sha256Arx
import Dsig.Curves.Sha512Arx
import Dsig.Compiler.SlabCallArx

/-! `lake exe arx-emit <dir>`: writes the `ARXP` programs that `dsig_slab::arx` loads,
`sha256_compress.arxp` (`Sha256Arx.prog`, proved by `Sha256Arx.prog_eval`) and
`sha512_compress.arxp` (`Sha512Arx.prog`, proved by `Sha512Arx.prog_eval`), and the circuit
`sha256_one_block.slcl` (`SlabArx.sha256OneBlock` with its block as an `arx` call: one SHA-256
compression with public outputs, `SlabArx.sha256OneBlock_sound` through
`SlabCall.ofSlabArx_sat`), and prints each file's size and its advice words per instance. -/

open Dsig.Compiler.Arx

def artifacts : List (String × ByteArray × Nat) :=
  [ ("sha256_compress.arxp", encode Dsig.Curves.Sha256Arx.prog, Dsig.Curves.Sha256Arx.prog.adviceWords),
    ("sha512_compress.arxp", encode Dsig.Curves.Sha512Arx.prog, Dsig.Curves.Sha512Arx.prog.adviceWords),
    ("sha256_one_block.slcl",
      Dsig.Compiler.SlabCall.encode (Dsig.Compiler.SlabCall.ofSlabArx Dsig.Compiler.SlabArx.sha256OneBlock),
      Dsig.Curves.Sha256Arx.prog.adviceWords) ]

def main (args : List String) : IO UInt32 := do
  let dir := args.headD "."
  IO.FS.createDirAll dir
  for (name, bytes, advice) in artifacts do
    IO.FS.writeBinFile (dir ++ "/" ++ name) bytes
    IO.println s!"{name} {bytes.size} bytes, {advice} advice words"
  return 0
