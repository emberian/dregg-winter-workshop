-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Ran.TokenReplay
import SolanaLift.Ran.CustodyExample
import SolanaLift.Vault.Emitted
import SolanaLift.Cpi.MappedFee
import Svm.Harness.PToken

/-!
Run `lake exe solana-token-frames [path/to/spl_token_2022.so]` from
solana-lift/lean. The optional second image is from trjitt/corpus/mainnet.
The caller uses the vault's walk, account metas, C ABI and token helpers.
The two initialized accounts receive transfers, then the source burns
tokens and changes its close and account authorities.
The emitted custody vault also takes both deposits and settles a supplied
receipt on both layouts. The replay check runs on its copied-buffer courses.
-/

namespace TokenFrames
open Svm SolanaLift SolanaLift.Ran SolanaLift.Vault SolanaLift.Vault.Kit

private def addr (n : UInt8) : Pubkey := ⟨⟨Array.replicate 32 n⟩, by simp [ByteArray.size]⟩

private def rentData := (⟨3480, 0x4000000000000000, 50⟩ : RentSysvar).encode

private def env (mapped : Bool) : ExecEnv :=
  { features := { active := fun g => (mapped || g != .virtual_address_space_adjustments) &&
      FeatureSet.all.active g }
    sysvars := ({} : SysvarCache).restoreOne .sysvarRent 1 rentData
    epochStakes := .unavailable, slot := 1 }

private def caller (key : List UInt64) (decimals : Nat) : Stm := .all [
  accounts, tokenId key,
  ixAccount 0 (acct 2) true false, ixAccount 1 (acct 1) false false,
  ixAccount 2 (acct 3) false false, ixAccount 3 (acct 5) false false,
  .st .b1 (lit ixData) 0 1, invoke (lit tokenAt) 4 1 none,
  newAccount key (acct 4) (acct 1) (acct 3 + lit aKey),
  tokenBy key tTransfer (acct 0) (acct 2) (acct 3) 250 false,
  ixAccount 0 (acct 0) true false, ixAccount 1 (acct 1) false false,
  ixAccount 2 (acct 4) true false, ixAccount 3 (acct 3) false true,
  .st .b1 (lit ixData) 0 12, .st .b8 (lit ixData) 1 125,
  .st .b1 (lit ixData) 9 (lit decimals), invoke (lit tokenAt) 4 10 none,
  tokenBy key tBurn (acct 0) (acct 1) (acct 3) 100 false,
  authority key (acct 0) (acct 3) 3 (acct 2 + lit aKey) false,
  authority key (acct 0) (acct 3) 2 (acct 4 + lit aKey) false]

private def course (elf : ByteArray) (program : Pubkey) (mapped : Bool) (decimals : Nat) :
    Except String Course := do
  let e := env mapped
  let key := (List.range 4).map (wordAt program.bytes)
  let built ← buildOf [caller key decimals]
  let callerAcc : Account := ⟨100, built.elf, .bpfLoader, true⟩
  let some rp := readyProgram e.features callerAcc | throw "caller did not load"
  let mint : Account := ⟨1461600, Bytes.le 4 1 ++ (addr 0x22).bytes ++ Bytes.u64le 1000000 ++
    ByteArray.mk #[6, 1] ++ Bytes.zeros 36, program, false⟩
  let data := (addr 0x11).bytes ++ (addr 0x22).bytes ++ Bytes.u64le 1000 ++ Bytes.zeros 93
  let blank : Account := ⟨2039280, Bytes.zeros 165, program, false⟩
  let t : TxnCtx := {
    keys := #[addr 0x55, addr 0x11, addr 0x66, addr 0x22, addr 0x77, .sysvarRent, program, addr 0x99]
    accounts := #[{ blank with data := data.set! 108 1 }, mint, blank,
      ⟨1000000, .empty, .systemProgram, false⟩, blank, ⟨1, rentData, .sysvarOwner, false⟩,
      ⟨100, elf, .bpfLoader, true⟩, callerAcc] }
  let ix : InstrInfo := ⟨7, (Array.range 7).map (fun i =>
    ⟨i, i, [0, 1, 2, 4].contains i, i == 3⟩), .empty⟩
  let .ok u := (t.beginTopLevel ix 0).push ix | throw "caller push failed"
  let .ok sr := serializeParameters (.ofFeatures e.features) u ix false | throw "serialization failed"
  return ⟨e, 4, u, ix, 1400000, rp, sr⟩

private def run (elf : ByteArray) (program : Pubkey) (mapped : Bool) : Except String Nat := do
  let c ← course elf program mapped 6
  let o := bpfExecute (executeInstrN c.n c.env) c.env c.table c.instr c.cu c.rp false
  unless o.result = .ok () do
    throw s!"caller failed at trace length {o.txn.trace.size}: {repr o.result}"
  let expected : List UInt64 := [1, 18, 3, 12, 8, 6, 6]
  unless o.txn.trace.size == 8 && o.txn.trace.toList.tail.map
      (fun x => (x.instr.data.get! 0).toUInt64) == expected do throw "unexpected CPI trace"
  let get (i : Nat) := (o.txn.accounts.getD i default).data
  unless loadLE (get 0) 64 8 == 525 && loadLE (get 1) 36 8 == 999900 &&
      loadLE (get 2) 64 8 == 250 && loadLE (get 4) 64 8 == 125 &&
      (get 0).extract 32 64 == (addr 0x77).bytes && (get 0).extract 133 165 == (addr 0x66).bytes do
    throw "incorrect amounts or authorities"
  let some receipt := Token.certify c | throw "missing token receipt"
  unless receipt.val == expected do throw "incomplete token receipt"
  -- A fourth call with incorrect decimals must invalidate the entire receipt.
  let bad ← course elf program mapped 7
  unless (Token.certify bad).isNone do throw "certified a failed checked transfer"
  return c.cu - o.cu

private def hexByte (x : UInt8) : String :=
  let s := String.ofList (Nat.toDigits 16 x.toNat)
  if x < 16 then "0" ++ s else s

/-- Use the upstream executable fixtures for self-transfers, duplicate
authority slots, delegates, wrapped SOL, bounds and refused instructions. -/
private def corpus (elf : ByteArray) : IO Unit := do
  let mut good := 0
  let mut refused := 0
  for mode in [:3] do
    let e : ExecEnv := {
      features := Harness.PToken.features mode, sysvars := {}
      epochStakes := .unavailable, slot := 469268065 }
    for c in Harness.PToken.cases do
      unless Token.tags.contains (c.data.get! 0).toUInt64 do continue
      let t : TxnCtx := {
        keys := #[.tokenProgram, addr 1, addr 2, addr 3, c.authority]
        accounts := #[⟨1, elf, .bpfLoader, true⟩, c.source, c.destination, c.mint, c.authorityAccount] }
      let ix : InstrInfo := ⟨0, c.indices.map (fun i =>
        ⟨i, i, if i == 1 then c.sourceWritable else i == 2 || i == 3,
          i == c.signerIndex && c.signer⟩), c.data⟩
      let accepted := Token.check maxInstructionStackDepth e (t.beginTopLevel ix 0) ix c.cu
      unless accepted == c.expected.isOk do
        throw (IO.userError s!"mode={mode} {c.name} expected {repr c.expected}, accepted={accepted}")
      if accepted then good := good + 1 else refused := refused + 1
  unless good > 0 && refused > 0 do throw (IO.userError "empty PToken regression set")
  IO.println s!"Svm.Harness.PToken across three layouts: {good} certified, {refused} refused"

def test (file digest : String) (program : Pubkey) : IO Unit := do
  let elf ← IO.FS.readBinFile file
  unless String.join ((Trjitt.SvmSyscalls.sha256 elf).data.toList.map hexByte) == digest do
    throw (IO.userError s!"wrong digest for {file}")
  if program == .tokenProgram then corpus elf
  for mapped in [false, true] do
    let label := s!"{file} mapped={mapped}"
    match run elf program mapped with
    | .error msg => throw (IO.userError s!"{label} {msg}")
    | .ok cu => IO.println s!"{label} tags=[1,18,3,12,8,6,6] CU={cu} wrong-decimals rejected"
  match CustodyExample.exercise elf program with
  | .error msg => throw (IO.userError s!"{file} vault_node.so {msg}")
  | .ok tags => IO.println s!"{file} vault_node.so both layouts, deposit tags={repr tags}, batch 1, cursor 2, reserve 34, replay rejected"

end TokenFrames

def main (args : List String) : IO Unit := do
  TokenFrames.test "../programs/spl_token.so"
    "8190d3f7ceb6cb7a7a8d8924bff89f9f611e15ce1f806f2b6237f3311a98f697" .tokenProgram
  if let [file] := args then
    TokenFrames.test file
      "15a2e615a42e20f31714bbaaee43002ae6f1cda2e8d7118243117ab3c1342e2d" SolanaLift.Cpi.MappedFee.program
