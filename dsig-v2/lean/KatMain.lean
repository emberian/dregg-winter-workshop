import Dsig.Piop.PiopKat
import Dsig.Piop.PiopZkKat
import Dsig.Emit.Aes128GcmFalsifiers
import Dsig.Emit.Aes128GcmFalsifiersGates
import Dsig.Emit.Aes128GcmFalsifiersLinks
import Dsig.Emit.Aes128GcmFalsifiersGhBool
import Dsig.Emit.Aes128GcmPtFalsifiers
import Dsig.Emit.Aes128GcmPtFalsifiersGates
import Dsig.Emit.Aes128GcmPtFalsifiersLinks
import Dsig.Spine.BinPcsVerifyKat
import Dsig.Spine.UniformZkByteVerifyKat

/-!
`dsig-kats [PREFIX...]`: run the executable known-answer and falsifier checks, compiled.

These checks evaluate the Lean model on concrete data (the differential PIOP and `BinPcs` verifier
KATs against the Rust transcripts, and the AES-128-GCM falsifiers). They are not theorems and nothing
imports them as proofs; as `#guard`s they ran through the interpreter on every build (about
thirty minutes of the critical path). Each module lists its checks in `kats_<Module>`. Exit code
`1` if any check fails; with arguments, only checks whose name starts with one of them run.
-/

open Dsig.Emit.Aes128Gcm.Falsifiers Dsig.Emit.Aes128Gcm.PtFalsifiers in
def checks : List (String × (Unit → Bool)) :=
  Dsig.Piop.PiopKat.kats_PiopKat ++ Dsig.Piop.PiopZkKat.kats_PiopZkKat ++
  kats_Aes128GcmFalsifiers ++ kats_Aes128GcmFalsifiersGates ++ kats_Aes128GcmFalsifiersLinks ++
  kats_Aes128GcmFalsifiersGhBool ++ kats_Aes128GcmPtFalsifiers ++ kats_Aes128GcmPtFalsifiersGates ++
  kats_Aes128GcmPtFalsifiersLinks ++ Dsig.Spine.BinPcsVerifyKat.kats_BinPcsVerifyKat ++
  Dsig.Spine.UniformZkByteVerifyKat.kats_UniformZkByteVerifyKat

def main (args : List String) : IO UInt32 := do
  let sel := checks.filter fun (n, _) => args.isEmpty || args.any (n.startsWith ·)
  if sel.isEmpty then
    IO.eprintln "dsig-kats: no check matches"; return 2
  -- Beside each other, as many as there are threads (`LEAN_NUM_THREADS`): one after another they take most of an hour.
  let runs ← sel.mapM fun (name, c) => do
    return (name, ← IO.asTask do
      let t0 ← IO.monoMsNow
      let ok ← IO.lazyPure c
      return (ok, (← IO.monoMsNow) - t0))
  let mut failed : List String := []
  for (name, run) in runs do
    let (ok, ms) ← IO.ofExcept (← IO.wait run)
    IO.println s!"{if ok then "PASS" else "FAIL"} {name} ({ms} ms)"
    (← IO.getStdout).flush
    unless ok do failed := name :: failed
  IO.println s!"dsig-kats: {sel.length - failed.length}/{sel.length} passed"
  return if failed.isEmpty then 0 else 1
