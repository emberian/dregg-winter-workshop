import Dsig.Curves.Circuits
import Dsig.Curves.Ed25519

/-! `lake exe dsig-curves-emit <dir>`: writes the curve circuits (`.slbc`) and their witness
recipes (`.wrec`) that `dsig-v2/crates/dsig-curves` loads. The crate keeps the two Ed25519
circuits gzipped (`gzip -9 ed25519_*.slbc ed25519_*.wrec`). -/

open Dsig.Compiler.SlabCircuit Dsig.Curves.Circuits

def artifacts : List (String × ByteArray) :=
  [ ("fieldmul.slbc", encodeSlabCircuitSlbc fieldMulCircuit), ("fieldmul.wrec", fieldMulRecipe),
    ("fieldmul_chain_32.slbc", encodeSlabCircuitSlbc (fieldMulChain 32)),
    ("fieldmul_chain_32.wrec", fieldMulChainRecipe 32),
    ("fieldmul_chain_128.slbc", encodeSlabCircuitSlbc (fieldMulChain 128)),
    ("fieldmul_chain_128.wrec", fieldMulChainRecipe 128),
    ("bench_mul_1024.slbc", encodeSlabCircuitSlbc (benchMul 1024)), ("bench_mul_1024.wrec", benchMulRecipe 1024),
    ("bench_mul_4096.slbc", encodeSlabCircuitSlbc (benchMul 4096)), ("bench_mul_4096.wrec", benchMulRecipe 4096),
    ("bench_adc_4096.slbc", encodeSlabCircuitSlbc (benchAdc 4096)), ("bench_adc_4096.wrec", benchAdcRecipe 4096),
    ("bench_adc_16384.slbc", encodeSlabCircuitSlbc (benchAdc 16384)), ("bench_adc_16384.wrec", benchAdcRecipe 16384),
    ("bench_read_4096.slbc", encodeSlabCircuitSlbc (benchRead 4096)), ("bench_read_4096.wrec", benchReadRecipe 4096),
    ("bench_read_16384.slbc", encodeSlabCircuitSlbc (benchRead 16384)), ("bench_read_16384.wrec", benchReadRecipe 16384),
    ("ed25519_1.slbc", encodeSlabCircuitSlbc (Dsig.Curves.Ed25519.ed25519Circuit 1)),
    ("ed25519_1.wrec", Dsig.Curves.Ed25519.ed25519Recipe 1),
    ("ed25519_3.slbc", encodeSlabCircuitSlbc (Dsig.Curves.Ed25519.ed25519Circuit 3)),
    ("ed25519_3.wrec", Dsig.Curves.Ed25519.ed25519Recipe 3) ]

def main (args : List String) : IO UInt32 := do
  let dir := args.headD "."
  for (name, bytes) in artifacts do
    IO.FS.writeBinFile (dir ++ "/" ++ name) bytes
    IO.println s!"{name} {bytes.size}"
  return 0
