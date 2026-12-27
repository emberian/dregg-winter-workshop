-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.TrjittBatch.Record
import SolanaLift.Cpi.Callee

/-! Reconstruct the same two transactions as sbpf_cfg_cost/trjitt_runs.rs.
No program or parameter data is recovered from the compiled witness. -/
namespace SolanaLift.TrjittBatch.Fixtures
open Svm
set_option autoImplicit false

def env : ExecEnv :=
  { features := {active := fun g => g != .direct_account_pointers_in_program_input}
    sysvars := {}, epochStakes := .unavailable, slot := 1, heapSize := 32768 }

private def addr (n : UInt8) : Pubkey := ⟨⟨Array.replicate 32 n⟩, by simp [ByteArray.size]⟩

private def holder : Account := ⟨1000000000,.empty,.systemProgram,false⟩
private def token (owner : UInt8) (amount : Nat) : Account :=
  let data := (addr 0x11).bytes ++ (addr owner).bytes ++ Bytes.u64le amount ++ Bytes.zeros 93
  ⟨2039280,data.set! 108 1,.tokenProgram,false⟩

private def mint : Account :=
  ⟨1461600,Bytes.le 4 1 ++ (addr 0x22).bytes ++ Bytes.u64le 1000000 ++
    ByteArray.mk #[6,1] ++ Bytes.zeros 36,.tokenProgram,false⟩

private def counter (amount : Nat) : Account :=
  ⟨5000000,(addr 0x22).bytes ++ Bytes.u64le amount,addr 0xc0,false⟩

def input (spl : Bool) : Except String (TxnCtx × InstrInfo) := do
  let keys := if spl then #[addr 0x55,addr 0x11,addr 0x66,addr 0x22,.tokenProgram]
    else #[addr 0xc1,addr 0x22,addr 0xc0]
  let accounts := if spl then #[token 0x22 1000000,mint,token 0x77 5,holder]
    else #[counter 3,holder]
  let data := if spl then ByteArray.mk #[12] ++ Bytes.u64le 250000 ++ ByteArray.mk #[6]
    else ByteArray.mk #[7]
  let n := accounts.size
  let ix : InstrInfo := ⟨n,(Array.range n).map (fun j => ⟨j,j,decide (j+1 < n),j+1 == n⟩),data⟩
  let tx : TxnCtx := {keys,accounts}
  let .ok t := (tx.beginTopLevel ix 0).push ix | throw "rejected instruction push"
  return (t,ix)

def run (elf record : ByteArray) (spl : Bool) : Except String Admitted := do
  let (tx,ix) ← input spl
  let d ← Path.RunDump.Run.parse record
  let invoke := executeInstrN 4 env
  let cert ← admit invoke env tx ix 200000 elf d
  let x := cert.row
  let out := x.job.execute
  let final := x.job.returned (x.cuts (Cfg.Receiver.visits x.key x.data).length)
  let expected := if spl then (tx.setAccount 0 (token 0x22 750000)).setAccount 2 (token 0x77 250005)
    else tx.setAccount 0 (counter 10)
  unless out.result = .ok () ∧ out.txn = expected ∧ out.txn = final.txn ∧
      final.result = out.result ∧ final.cu = out.cu ∧ out.cu + d.steps = 200000 do
    throw "wrong transaction write-back"
  unless x.data.initialR2 != 0 && x.data.initialR2 == x.job.start.getReg 2 do
    throw "wrong data pointer"
  let badIx := {ix with data := ix.data.set! 0 0}
  if let .ok _ := admit invoke env tx badIx 200000 elf d then throw "accepted changed transaction"
  return cert

def calls (elf : ByteArray) (close : Bool) : Except String Admitted := do
  let (base,ix) : TxnCtx × InstrInfo := if close then
      ({keys := #[addr 0x55,addr 0x66,addr 0x22,.tokenProgram]
        accounts := #[token 0x22 0,token 0x77 5,holder]},
        ⟨3,#[⟨0,0,true,false⟩,⟨1,1,true,false⟩,⟨2,2,false,true⟩],⟨#[9]⟩⟩)
    else
      ({keys := #[addr 0xc1,addr 0x22,addr 0x33,.systemProgram,addr 0xc0]
        accounts := #[counter 3,holder,holder,⟨1,.empty,.nativeLoader,true⟩,⟨1,elf,.bpfLoader,true⟩]},
        ⟨4,#[⟨0,0,false,false⟩,⟨1,1,true,true⟩,⟨2,2,true,false⟩,⟨3,3,false,false⟩],⟨#[3,7]⟩⟩)
  let .ok tx := (base.beginTopLevel ix 0).push ix | throw "rejected handler case"
  let cert ← fromRuntime (executeInstrN 4 env) env tx ix 200000 elf
  let w := cert.row.data
  let out := cert.row.job.execute
  unless out.result = .ok () ∧ w.exitCode = 0 do throw s!"program returned {w.exitCode}"
  let receiver := fun (i : Nat) => (out.txn.accounts[i]?).map (·.lamports)
  if close then
    unless w.calls.map (·.key) == #[0x3770fb22] && w.used == 128 && receiver 0 == some 0 && receiver 1 == some 4078560 &&
        out.txn.resizeDelta + 165 == tx.resizeDelta do throw s!"close effects {w.calls.map (·.key)} {receiver 0} {receiver 1} {out.txn.resizeDelta}"
  else
    unless (Cfg.invocations w.calls.toList).length == 1 && receiver 1 == some 999999993 &&
        receiver 2 == some 1000000007 do throw "tip effects"
  if (Cfg.Receiver.receive cert.row.job cert.row.key {w with calls := #[]}).isSome then
    throw "accepted missing calls"
  return cert

end SolanaLift.TrjittBatch.Fixtures

def main (args : List String) : IO Unit := do
  let counterElf::counterRecord::tokenElf::tokenRecord::dirs := args
    | throw (IO.userError "usage: solana-trjitt-mapped-test COUNTER_ELF COUNTER_RUN TOKEN_ELF TOKEN_RUN [OUT_DIR]")
  for (elf,record,spl) in [(counterElf,counterRecord,false),(tokenElf,tokenRecord,true)] do
    let c ← IO.ofExcept (SolanaLift.TrjittBatch.Fixtures.run
      (← IO.FS.readBinFile elf) (← IO.FS.readBinFile record) spl)
    IO.println s!"admitted {record}: r2={c.row.data.initialR2} cu={c.row.data.used} mappings={c.row.data.accounts.size}"

  for (name,elf,close) in [("close",tokenElf,true),("tip",counterElf,false)] do
    let c ← IO.ofExcept (SolanaLift.TrjittBatch.Fixtures.calls (← IO.FS.readBinFile elf) close)
    let w := c.row.data
    IO.println s!"admitted {name}: cu={w.used} calls={w.calls.size} ram={w.memory.size}"
    if let [dir] := dirs then IO.FS.writeBinFile (dir ++ "/" ++ name ++ ".wit") w.encode
