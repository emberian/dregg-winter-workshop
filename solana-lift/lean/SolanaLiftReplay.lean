import SolanaLift.Decode
import SolanaLift.CheckedDecode
import SolanaLift.Refine.Loaded
import Trjitt.MainnetInputs

/-!
Replay a chain of SPL Token transfers on the mainnet program and write the
cycle's inputs.

The first input is trjitt's recorded Transfer scenario
(`Trjitt.MainnetBench.splTokenScenarios`, label `Transfer`). Each later input
is the input buffer the previous run left, with the next amount written into
the instruction. For every step this executable checks the pinned ELF digest,
certifies the ELF (`Trjitt.Decompile.SplToken.certify`: loader, verifier,
entry, the 76 lifted words) and relates it to the `Svm` runtime model's load
of the same bytes (`SolanaLift.Refine.certifyRuntime`, which yields `ProgRel`),
checks `checks` (so `decode_serialized` gives the
`Serialized` hypothesis of `executes` for that buffer), runs the reference
machine `runFuel` and requires success with r0 = 0.

The output file is little-endian 64-bit words: the 62 words of the first
state, then per step the 6 published words and the 62 state words that the
reference run left in its input buffer. The cargo test checks that the
circuit's solved successor state equals those words.

With `checked`, the chain is of TransferChecked instead: the first input is
trjitt's `transferCheckedInput` (source, mint, destination, owner; tag 12,
the amount, decimals 6), the path certificate is
`Trjitt.Decompile.SplToken.certifyChecked`, `checkedChecks` gives the
`CheckedSerialized` hypothesis of `checked_executes`, and the words are the
83 state words and 7 published words of `SolanaLift.Checked.checkedStep`.

From solana-lift/lean:
`lake exe solana-lift-replay ../programs/spl_token.so ../artifacts/spl_token_transfer.chain`,
`lake exe solana-lift-replay checked ../programs/spl_token.so ../artifacts/spl_token_transfer_checked.chain`,
`lake exe solana-lift-replay certify <elf>` (only `certifyRuntime`, on any ELF).
-/

open Trjitt Trjitt.Sbpf Trjitt.MainnetBench Trjitt.SvmSyscalls
open Trjitt.Decompile.SplToken SolanaLift SolanaLift.Transfer

/-- `sha256` of `spl_token.so` in trjitt's `corpus/mainnet.sha256`. -/
def pinned : String := "8190d3f7ceb6cb7a7a8d8924bff89f9f611e15ce1f806f2b6237f3311a98f697"

/-- Every feature active except `virtual_address_space_adjustments`: the replay runs the
program on one copied input buffer, the layout of a runtime without it. The leaf theorems
cover current mainnet's mapped layout too (`SolanaLift.Path.InputLayout`), and
`solana-lift-slot` certifies the program under the feature set of a mainnet slot. -/
def features : Svm.FeatureSet := { active := fun g => g != Svm.Feature.virtual_address_space_adjustments }

def amounts : List UInt64 := [250000, 1, 4242, 99999, 7, 123456, 3, 65536]

private def hexByte (x : UInt8) : String :=
  let ds := String.ofList (Nat.toDigits 16 x.toNat)
  if x < 16 then "0" ++ ds else ds

private def pushWord (out : ByteArray) (x : Word) : ByteArray := Id.run do
  let mut o := out
  for i in [:8] do o := o.push (x.toNat / 2 ^ (8 * i) % 256).toUInt8
  return o

private def setAmount (b : ByteArray) (v : UInt64) : ByteArray :=
  writeBytesLE b (ixAt (authLength b) + 1) .b8 v

def checkedAmounts : List UInt64 := [250000, 1, 4242, 99999]

private def setCheckedAmount (b : ByteArray) (v : UInt64) : ByteArray :=
  writeBytesLE b (Checked.checkedIx (Checked.checkedAuthLength b) + 1) .b8 v

def replayChecked (elf : ByteArray) (outPath : String) : IO Unit := do
  let c ← match SolanaLift.Refine.certifyRuntime features elf with
    | .ok c => pure c
    | .error e => throw (IO.userError e)
  -- `RuntimeCertificate.checked`: the path certificate has the runtime certificate's image and program.
  match certifyChecked elf with
  | .ok _ => pure ()
  | .error e => throw (IO.userError s!"TransferChecked path: {e}")
  let mut b := transferCheckedInput .empty
  let mut out := ByteArray.empty
  for i in [:83] do out := pushWord out (Checked.checkedDecode b i)
  let mut first := true
  for amount in checkedAmounts do
    unless first do b := setCheckedAmount b amount
    first := false
    unless Checked.checkedChecks b do throw (IO.userError "input outside the CheckedSerialized layout")
    let ix := Checked.checkedIx (Checked.checkedAuthLength b)
    unless readU64LE b (ix + 1) == amount do throw (IO.userError "amount")
    let vm := scenarioVm c.image c.prog b 200000
    let .halt .ok st := runFuel c.prog (solanaBuiltinSyscallHandler (.ofProgram c.prog)) 1000 vm
      | throw (IO.userError "reference run did not succeed")
    unless st.getReg 0 == 0 do throw (IO.userError "nonzero return")
    let after := st.mem.input.data
    for i in [83:90] do out := pushWord out (Checked.checkedDecode b i)
    for i in [:83] do out := pushWord out (Checked.checkedDecode after i)
    IO.println s!"amount {amount}, decimals {b.get! (ix + 9)}: {(vm.cu - st.cu).toInt} instructions, source {readU64LE b 160} → {readU64LE after 160}, destination {readU64LE b 21088} → {readU64LE after 21088}"
    b := after
  IO.FS.writeBinFile outPath out
  IO.println s!"{checkedAmounts.length} steps, {out.size / 8} words"

/-- `certify <elf>`: whether `certifyRuntime` relates the two loaders on any ELF (trjitt's
    loader and verifier, `Svm.Elf.load`, `progRelB` slot by slot, the read-only windows and
    the runtime's verifier), under `features`. -/
def certifyOnly (elfPath : String) : IO Unit := do
  let elf ← IO.FS.readBinFile elfPath
  match SolanaLift.Refine.certifyRuntime features elf with
  | .ok c =>
    IO.println s!"{elfPath}: runtime certificate ok: sBPF {repr c.image.version}, {c.prog.numSlots} slots, entry {c.prog.entryPc}, Svm text {(c.loaded.toProgram features).text.size} words, read-only {c.image.rodata.size} bytes (Svm {c.loaded.rodataSz})"
  | .error e => throw (IO.userError s!"{elfPath}: {e}")

def main (args : List String) : IO Unit := do
  if let ["certify", elfPath] := args then return (← certifyOnly elfPath)
  let (checked, elfPath, outPath) ← match args with
    | [elfPath, outPath] => pure (false, elfPath, outPath)
    | ["checked", elfPath, outPath] => pure (true, elfPath, outPath)
    | _ => throw (IO.userError "usage: solana-lift-replay [checked] <elf> <out> | certify <elf>")
  let elf ← IO.FS.readBinFile elfPath
  let digest := String.join ((sha256 elf).data.toList.map hexByte)
  unless digest == pinned do throw (IO.userError s!"ELF digest {digest} is not the pinned program")
  if checked then return (← replayChecked elf outPath)
  let rc ← match SolanaLift.Refine.certifyRuntime features elf with
    | .ok c => pure c
    | .error e => throw (IO.userError e)
  -- The Transfer path's certificate carries the runtime certificate's image and program
  -- (`RuntimeCertificate.transfer`); the run below uses the runtime certificate's.
  match Trjitt.Decompile.SplToken.certify elf with
  | .ok _ => pure ()
  | .error e => throw (IO.userError s!"Transfer path: {e}")
  let c := rc
  let some sc := splTokenScenarios.find? (·.label == "Transfer")
    | throw (IO.userError "missing Transfer scenario")
  let mut b := sc.input
  let mut out := ByteArray.empty
  for i in [:62] do out := pushWord out (decode b i)
  let mut first := true
  for amount in amounts do
    unless first do b := setAmount b amount
    first := false
    unless checks b do throw (IO.userError "input outside the Serialized layout")
    unless readU64LE b (ixAt (authLength b) + 1) == amount do throw (IO.userError "amount")
    let vm := scenarioVm c.image c.prog b 200000
    let .halt .ok st := runFuel c.prog (solanaBuiltinSyscallHandler (.ofProgram c.prog)) 1000 vm
      | throw (IO.userError "reference run did not succeed")
    unless st.getReg 0 == 0 do throw (IO.userError "nonzero return")
    let after := st.mem.input.data
    for i in [62:68] do out := pushWord out (decode b i)
    for i in [:62] do out := pushWord out (decode after i)
    IO.println s!"amount {amount}: {(vm.cu - st.cu).toInt} instructions, source {readU64LE b 160} → {readU64LE after 160}, destination {readU64LE b 10664} → {readU64LE after 10664}"
    b := after
  IO.FS.writeBinFile outPath out
  IO.println s!"{amounts.length} steps, {out.size / 8} words"
