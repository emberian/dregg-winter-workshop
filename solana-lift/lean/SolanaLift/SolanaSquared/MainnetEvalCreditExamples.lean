-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Ran.Log
import SolanaLift.SolanaSquared.MainnetEvalCreditInputs
import SolanaLift.SolanaSquared.MainnetEvalCreditNative
import SolanaLift.Vault.CleanLedgerRuns

/-!
# Controls for the two claim paths

Run the custody entry point with the constant test hash of CleanLedgerRuns.
The token control deliberately supplies a different callee from SPL. It
observes the request and pays nobody. The handler still succeeds because
its own final balance check observes only the reserve. This control is
about the handler and cannot supply the deployed-program certificate.
-/

namespace SolanaLift.Vault.Clean.Credit.Examples
open Trjitt.Sbpf Kit SolanaLift.Vault.Clean.Runs

private def lastBox : Clean.Runs.Given := .acc false true (b32 7) pidB 3000
  (leB 8 (word "SSQOUTBX") ++ b32 7 ++ b32 40 ++ leB 8 1 ++ leB 8 0 ++ z 256)

private def nativeFinal (box : Clean.Runs.Given) : Option Nat :=
  let as := [vault 500 9000000 0,box,wallet 40,.again 2]
  match main.eval flatRuntime statements 200 0 (memory as (claim 1000)) with
  | .ok m => some (lamportsOf m (Clean.Runs.at_ as 2))
  | _ => none

-- The opener receives the 1,000 claimed, and 3,000 rent only at close.
#guard nativeFinal outbox == some 2000
#guard nativeFinal lastBox == some 5000

private def program := Life.tokenKey.flatMap (leB 8)
private def ata (key owner : UInt8) (amount : UInt64) : Clean.Runs.Given :=
  .acc false true (b32 key) program 1000
    (b32 55 ++ b32 owner ++ leB 8 amount ++ z 36 ++ [1] ++ z 56)

private def accountsFor (owner : UInt8) : List Clean.Runs.Given := [
  vault 500 9000000 0, lastBox, ata 50 owner 31, wallet 40, ata 77 21 900,
  .acc false false (b32 55) program 1000 (z 44 ++ [6,1] ++ z 36),
  .acc false false program (b32 12) 1000 [], .again 0]

private def onlyDebit (as : List Clean.Runs.Given) : Runtime := fun k vs g =>
  if k = sysFindPda ∧ wd g (nameAt 0) = some (word "SSQRESRV") then
    match vs with
    | [_, _, _, addr, bump] => ((write (b32 77) addr g).bind (write [255] bump)).map (0, ·)
    | _ => none
  else if k = sysInvoke then do
    guard (vs = Ran.Credit.args)
    guard (g.load .b1 (.ofNat ixData) = some 12)
    guard (wd g (ixData+1) = some 70)
    guard (g.load .b1 (.ofNat (ixData+9)) = some 6)
    guard (wd g (metasAt+32) = some (.ofNat (Clean.Runs.at_ as 2 + aKey)))
    let m ← write (leB 8 830) (.ofNat (Clean.Runs.at_ as 4 + (aData + tkAmount))) g
    return (0,m)
  else flatRuntime k vs g

private def ask (owner : UInt8) (decimals : UInt64) : Option (Nat × Nat) :=
  let as := accountsFor owner
  let ix := [4] ++ leB 8 8 ++ leB 8 0 ++ b32 55 ++ leB 8 70 ++ leB 8 decimals ++ b32 40 ++ z 32 ++ z 352
  match main.eval (onlyDebit as) statements 200 0 (memory as ix) with
  | .ok m => some (tokensOf m (Clean.Runs.at_ as 4), tokensOf m (Clean.Runs.at_ as 2))
  | _ => none

#guard ask 40 6 == some (830,31)
#guard ask 41 6 == none
#guard ask 40 262 == none
end SolanaLift.Vault.Clean.Credit.Examples

/-!
## Running both images under SVM

The outbox is a supplied fixture. Its root opens the direct token exit
at index zero. The emitted vault calls the supplied classic program
and pays the opener when it closes the outbox. No receipt verifier or
ledger execution is simulated here.
-/

namespace SolanaLift.Ran.Credit.Example
open Svm
set_option autoImplicit false

private def addr (i : UInt8) : Pubkey := ⟨⟨Array.replicate 32 i⟩, by simp [ByteArray.size]⟩
private def pid := addr 91
private def recipient := addr 6
private def mint := addr 12

private def pda (name : String) (seeds : List ByteArray) : Except String (Pubkey × UInt8) := do
  let some (key,bump) := search (dgK pid) ((name.toUTF8 :: seeds).map (·.data.toList))
    | throw "no PDA"
  return (keyOfDg key,bump)

private def ata (owner : Pubkey) (balance : Nat) : Account :=
  let data := mint.bytes ++ owner.bytes ++ Bytes.u64le balance ++ Bytes.zeros 93
  ⟨2039280,data.set! 108 1,.tokenProgram,false⟩

/-- Exercise the copied layout of Course. Inspect the returned table and
the invoked program, instruction bytes and account indices of its trace. -/
def exercise (elf : ByteArray) : Except String (Nat × Nat × Nat) := do
  let image ← Vault.Clean.build
  let ns := Bytes.zeros 32
  let (vault,bump) ← pda "SSQVAULT" [recipient.bytes,ns]
  let (ob,_) ← pda "SSQOUTBX" [vault.bytes,Bytes.u64le 0]
  let (reserve,_) ← pda "SSQRESRV" [vault.bytes,mint.bytes]
  let v := "SSQVAULT".toUTF8 ++ recipient.bytes ++ ns ++ Bytes.zeros 336 ++
    ByteArray.mk #[bump] ++ Bytes.zeros 7
  let leaf := Bytes.u64le 0 ++ mint.bytes ++ Bytes.u64le 70 ++ Bytes.u64le 6 ++
    recipient.bytes ++ Bytes.zeros 32
  let mut h := Crypto.Keccak256.hash ("SSQEXIT3".toUTF8 ++ vault.bytes ++ leaf)
  for _ in [:11] do
    h := Crypto.Keccak256.hash ("SSQENOD3".toUTF8 ++ h ++ Bytes.zeros 32)
  let box := "SSQOUTBX".toUTF8 ++ h ++ recipient.bytes ++ Bytes.u64le 1 ++ Bytes.zeros 264
  let md := Bytes.le 4 1 ++ recipient.bytes ++ Bytes.u64le 1000000 ++ ByteArray.mk #[6,1] ++ Bytes.zeros 36
  let t : TxnCtx := {
    keys := #[recipient,vault,ob,addr 7,reserve,mint,.tokenProgram,pid]
    accounts := #[⟨2^40,.empty,.systemProgram,false⟩,⟨9000000,v,pid,false⟩,
      ⟨4000000,box,pid,false⟩,ata recipient 31,ata vault 900,⟨1461600,md,.tokenProgram,false⟩,
      ⟨100,elf,.bpfLoader,true⟩,⟨100,image.elf,.bpfLoader,true⟩] }
  let data := ByteArray.mk #[4] ++ Bytes.u64le 0 ++ leaf ++ Bytes.zeros 352
  let ci : CompiledInstr := ⟨7,#[1,2,3,0,4,5,6,1],data⟩
  let tx : Txn := ⟨⟨1,0,3,t.keys,Bytes.zeros 32,#[ci]⟩,.legacy⟩
  let ix := tx.instrInfo #[true,true,true,true,true,false,false,false] ci
  let env : ExecEnv := {
    features := { active := fun f => f != .virtual_address_space_adjustments && FeatureSet.all.active f }
    sysvars := {}, epochStakes := .unavailable, slot := 7 }
  let .ok u := (t.beginTopLevel ix 0).push ix | throw "push failed"
  let some (rp,false) := env.bpfTarget? u ix | throw "vault did not load"
  let .ok sr := serializeParameters (.ofFeatures env.features) u ix false | throw "serialization failed"
  let c : Course := ⟨env,4,u,ix,1400000,rp,sr⟩
  unless ownerInputs c elf do throw "owner path did not certify"
  if ownerInputs c .empty then throw "accepted an unrelated program image"
  let result := c.done
  unless result.result = .ok () do throw s!"claim failed: {repr result.result}"
  let some child := result.txn.trace[1]? | throw "missing transfer"
  unless result.txn.trace.size == 2 && child.instr.programIdx == 6 &&
      child.instr.accounts.map (·.indexInTxn) == #[4,5,3,1] &&
      child.instr.data == ByteArray.mk #[12] ++ Bytes.u64le 70 ++ ByteArray.mk #[6] do
    throw "wrong TransferChecked"
  let src := result.txn.accounts.getD 4 default
  let dst := result.txn.accounts.getD 3 default
  let closed := result.txn.accounts.getD 2 default
  unless loadLE src.data 64 8 == 830 && loadLE dst.data 64 8 == 101 &&
      dst.data.extract 0 32 == mint.bytes && dst.data.extract 32 64 == recipient.bytes &&
      closed.data.size == 0 && closed.lamports == 0 do throw "unexpected write-back"
  return (loadLE src.data 64 8, loadLE dst.data 64 8, c.cu - result.cu)

end SolanaLift.Ran.Credit.Example
