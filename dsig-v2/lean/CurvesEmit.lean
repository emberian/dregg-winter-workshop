import Dsig.Curves.Circuits
import Dsig.Curves.Ed25519
import Dsig.Curves.HashCircuit

/-! `lake exe dsig-curves-emit <dir>`: writes the curve circuits (`.slbc`) and their witness
recipes (`.wrec`) that `dsig-v2/crates/dsig-curves` loads. The crate keeps the Ed25519
circuit gzipped (`gzip -9 ed25519_2.slbc ed25519_2.wrec`). `ed25519_hash_2x2` is the binary half of
the linked route (`HashCircuit.hashCircuit`) for two signatures of two blocks each. -/

open Dsig.Compiler.SlabCircuit Dsig.Curves.Circuits

def artifacts : List (String × ByteArray) :=
  [ ("fieldmul.slbc", encodeCurveCircuit fieldMulCircuit), ("fieldmul.wrec", fieldMulRecipe),
    ("fieldmul_chain_32.slbc", encodeCurveCircuit (fieldMulChain 32)),
    ("fieldmul_chain_32.wrec", fieldMulChainRecipe 32),
    ("fieldmul_chain_128.slbc", encodeCurveCircuit (fieldMulChain 128)),
    ("fieldmul_chain_128.wrec", fieldMulChainRecipe 128),
    ("bench_mul_1024.slbc", encodeCurveCircuit (benchMul 1024)), ("bench_mul_1024.wrec", benchMulRecipe 1024),
    ("bench_mul_4096.slbc", encodeCurveCircuit (benchMul 4096)), ("bench_mul_4096.wrec", benchMulRecipe 4096),
    ("bench_wide_1024.slbc", encodeCurveCircuit (benchWide 1024)), ("bench_wide_1024.wrec", benchWideRecipe 1024),
    ("bench_wide_4096.slbc", encodeCurveCircuit (benchWide 4096)), ("bench_wide_4096.wrec", benchWideRecipe 4096),
    ("bench_adc_4096.slbc", encodeCurveCircuit (benchAdc 4096)), ("bench_adc_4096.wrec", benchAdcRecipe 4096),
    ("bench_adc_16384.slbc", encodeCurveCircuit (benchAdc 16384)), ("bench_adc_16384.wrec", benchAdcRecipe 16384),
    ("bench_read_4096.slbc", encodeSlabCircuitSlbc (benchRead 4096)), ("bench_read_4096.wrec", benchReadRecipe 4096),
    ("bench_read_16384.slbc", encodeSlabCircuitSlbc (benchRead 16384)), ("bench_read_16384.wrec", benchReadRecipe 16384),
    ("ed25519_2.slbc", encodeCurveCircuit (Dsig.Curves.Ed25519.ed25519Circuit 2)),
    ("ed25519_2.wrec", Dsig.Curves.Ed25519.ed25519Recipe 2),
    ("ed25519_hash_2x2.slbc", encodeCurveCircuit (Dsig.Curves.HashCircuit.hashCircuit [2, 2])),
    ("ed25519_hash_2x2.wrec", Dsig.Curves.HashCircuit.hashRecipe [2, 2]) ]

def main (args : List String) : IO UInt32 := do
  let dir := args.headD "."
  for (name, bytes) in artifacts do
    IO.FS.writeBinFile (dir ++ "/" ++ name) bytes
    IO.println s!"{name} {bytes.size}"
  return 0
