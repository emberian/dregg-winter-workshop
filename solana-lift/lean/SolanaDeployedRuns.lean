-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SolanaSquaredSbpfFiles
import Trjitt.MainnetInputs

/-!
The two programs whose runs the kernel has evaluated are the programs in the files.

`counter_counts` (SolanaLift.SolanaSquaredSbpfRuns) is about a certified ELF with `IsCounter`, and `tokenRun_proves`
(PanZk.Zkvm.SbpfSparseSound.TokenRun) about a program with `tokenSlots`. This executable certifies the two files with
`certifyRuntime` and evaluates both conditions, and it stops with an error when one fails. The kernel cannot do this step:
a file is a list of bytes to it.

`solana-deployed-runs COUNTER SPL_TOKEN OUT` writes what it found to OUT. The counter is kept as `programs/crossing_counter.elf`: the
program as it was built at c437107d86, since a build of today has other bytes.
-/

open SolanaLift Trjitt Trjitt.SvmSyscalls
open SolanaLift.SolanaSquared.SbpfFiles

private def hex (b : ByteArray) : String :=
  String.join (b.data.toList.map fun x =>
    let ds := String.ofList (Nat.toDigits 16 x.toNat)
    if x < 16 then "0" ++ ds else ds)

private def pin (name want : String) (elf : ByteArray) : IO Unit := do
  let have_ := hex (sha256 elf)
  unless have_ == want do throw (IO.userError s!"{name}: SHA-256 {have_}, not {want}")

def main (args : List String) : IO Unit := do
  let [counter, token, out] := args | throw (IO.userError "usage: solana-deployed-runs COUNTER SPL_TOKEN OUT")
  let elf ← IO.FS.readBinFile counter
  pin counter "52a0e774bfaec79cdd50f534be78a778d1a1f38f5e31f428ff35a0a9b812983d" elf
  match Refine.certifyRuntime legacy elf with
  | .error e => throw (IO.userError s!"{counter}: {e}")
  | .ok rc => unless isCounter rc do throw (IO.userError s!"{counter} is not the program of counterRun")
  let elf ← IO.FS.readBinFile token
  pin token "8190d3f7ceb6cb7a7a8d8924bff89f9f611e15ce1f806f2b6237f3311a98f697" elf
  match Refine.certifyRuntime legacy elf with
  | .error e => throw (IO.userError s!"{token}: {e}")
  | .ok rc => unless isToken rc do throw (IO.userError s!"{token} is not the program of tokenRun")
  IO.FS.writeFile out "crossing_counter.so: counterRun\nspl_token.so: tokenRun\n"
