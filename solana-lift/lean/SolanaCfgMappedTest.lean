-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Cfg.ReceiverCheck
import SolanaLift.Cpi.Callee
import SolanaLift.Layout.Same
import SolanaLift.Refine.Loaded
import Trjitt.SvmSyscalls

/-!
# Exercise the registered token book on the SVM's own mappings

The four instructions match the synthetic transactions of sbpf_cfg_cost.rs.
Run the pinned ELF with direct account mapping. Record the handler's actual
arguments, meter and result and retain the region bytes before read-back.
Compare the complete transaction after read-back to the expected one.
-/
namespace SolanaLift.Cfg.MappedTest
open Svm
set_option autoImplicit false

/-- The fixture uses the ABI with zero in r2 and no account-pointer trailer. -/
def env : ExecEnv :=
  { features := { active := fun g =>
      g != .provide_instruction_data_offset_in_vm_r2 && g != .direct_account_pointers_in_program_input }
    sysvars := {}, epochStakes := .unavailable, slot := 1, heapSize := 32768 }

def budget : Nat := 200000
def invoke : Invoker := executeInstrN 4 env
def handler (rp : ReadyProgram) : SyscallHandler InvokeCtx :=
  syscallHandler env.features rp.program.memCfg invoke

private def addr (n : UInt8) : Pubkey := ⟨⟨Array.replicate 32 n⟩, by simp [ByteArray.size]⟩

private def token (owner : UInt8) (amount : Nat) : Account :=
  let data := (addr 0x11).bytes ++ (addr owner).bytes ++ Bytes.u64le amount ++ Bytes.zeros 93
  ⟨2039280, data.set! 108 1, .tokenProgram, false⟩

private def mint : Account :=
  ⟨1461600, Bytes.le 4 1 ++ (addr 0x22).bytes ++ Bytes.u64le 1000000 ++
    ByteArray.mk #[6, 1] ++ Bytes.zeros 36, .tokenProgram, false⟩

def input (i : Nat) : Except String (TxnCtx × InstrInfo) := do
  unless i < 4 do throw "unknown token case"
  let checked := i == 1 || i == 3
  let close := i == 2
  let mut keys := #[addr 0x55]
  let mut accounts := #[token 0x22 (if close then 0 else 1000000)]
  let mut data := ByteArray.mk #[if checked then 12 else if close then 9 else 3]
  if !close then data := data ++ Bytes.u64le 250000
  if checked then
    keys := keys.push (addr 0x11)
    accounts := accounts.push mint
    data := data.push (if i == 1 then 6 else 7)
  keys := keys ++ #[addr 0x66, addr 0x22, .tokenProgram]
  accounts := accounts ++ #[token 0x77 5, ⟨1000000000, .empty, .systemProgram, false⟩]
  let n := accounts.size
  let ix : InstrInfo := ⟨n, (Array.range n).map (fun j => ⟨j, j, decide (j+1 < n), j+1 == n⟩), data⟩
  let tx : TxnCtx := { keys, accounts }
  let .ok t := (tx.beginTopLevel ix 0).push ix | throw "SVM rejected instruction push"
  return (t, ix)

private def expected (i : Nat) (t : TxnCtx) : TxnCtx :=
  if i == 3 then t
  else if i == 2 then
    let paid := { token 0x77 5 with lamports := 4078560 }
    let closed : Account := ⟨0, .empty, .systemProgram, false⟩
    { (t.setAccount 0 closed).setAccount 1 paid with resizeDelta := t.resizeDelta - 165 }
  else (t.setAccount 0 (token 0x22 750000)).setAccount (i+1) (token 0x77 250005)

/-- Only the close writes during a syscall. Check the entire header of
account zero, including the bytes before the cleared range. -/
private def observe (k : UInt32) (pc : Nat) (a b : VmState) : Except String Path.RunDump.Sys := do
  let args := #[a.getReg 1, a.getReg 2, a.getReg 3, a.getReg 4, a.getReg 5]
  let mut changes : Array (UInt64 × ByteArray) := #[]
  if k == 0x3770fb22 then
    let some r := a.mem.input[0]? | throw "missing header before memset"
    let some s := b.mem.input[0]? | throw "missing header after memset"
    unless r.vaddrOffset == 0 && r.data.size == 96 && s.data == r.data.extract 0 48 ++ Bytes.zeros 48 do
      throw "unexpected CloseAccount memset"
    changes := #[(0x400000030, s.data.extract 48 96)]
  else
    unless k == 0x207559bd && a.mem.input.map (·.data) == b.mem.input.map (·.data) do
      throw "unexpected call or write"
  return { key := k, pc, args, cuBefore := a.cu, cuAfter := b.cu, r0 := b.getReg 0
           status := 0, callee := none, changes, sizes := b.mem.input.map (·.data.size) }

/-- Instrument the SVM interpreter at its syscall boundary. -/
private def collect (rp : ReadyProgram) :
    Nat → VmState → InvokeCtx → Array Path.RunDump.Sys → Nat →
    Except String (VmState × InvokeCtx × Array Path.RunDump.Sys × Nat)
  | 0, _, _, _, _ => .error "SVM failed to exit"
  | n+1, v, x, calls, count => do
    match Svm.step rp.program v with
    | .fault f _ => throw s!"SVM fault at PC {v.pc} ({repr f})"
    | .exit w => return (w, x, calls, count+1)
    | .next w => collect rp n w x calls (count+1)
    | .syscall k a =>
      let response := handler rp k a x
      let .ok () := response.status | throw s!"SVM syscall failed at PC {v.pc}"
      let b := { response.vm with cu := min response.vm.cu a.cu }
      let c ← observe k v.pc a b
      collect rp n b response.env (calls.push c) (count+1)

structure Sample where
  rp : ReadyProgram
  t : TxnCtx
  ix : InstrInfo
  sr : Serialized
  start : VmState
  ctx : InvokeCtx
  final : VmState
  last : InvokeCtx
  out : InstrOutcome
  dump : Path.RunDump.Run
  key : Codec.Key
  witness : Codec.Witness

def recordCase (elf : ByteArray) (i : Nat) : Except String Sample := do
  let (t, ix) ← input i
  -- certifyRuntime uses Svm.Elf.load and checks both loaders and verifiers.
  let rc ← Refine.certifyRuntime env.features elf
  let rp : ReadyProgram := ⟨rc.loaded, rc.loaded.toProgram env.features⟩
  let key ← Token.key elf rc.image rc.prog
  let .ok sr := serializeParameters (.ofFeatures env.features) t ix false
    | throw "SVM serialization failed"
  let start := Layout.startVm env t ix (budget - heapCost env.heapSize) rp sr
  let ctx := Layout.startCtx env t ix sr
  unless rp.program.vasAdjust && sr.regions.any (·.direct) do throw "expected direct account layout"
  let (final, last, sys, steps) ← collect rp (start.cu+1) start ctx #[] 0
  let out := Svm.bpfExecute invoke env t ix budget rp false
  let back := Svm.bpfReturn (.ofFeatures env.features) sr last.txn ix false final
  unless out.txn = back.txn ∧ out.result = back.result ∧ out.cu = back.cu do
    throw "recorded run differs from bpfExecute"
  let status : Completion InstrError := if i == 3 then .fail (.custom 18) else .ok ()
  unless out.result = status ∧ out.txn = expected i t do
    throw s!"unexpected SVM write-back or result in case {i}"
  let used := #[76, 105, 128, 223][i]!
  unless steps == #[76, 105, 118, 123][i]! && final.cu + used == start.cu &&
      final.getReg 0 == (if i == 3 then 18 else 0) do
    throw s!"case {i} took {steps} steps, returned {final.getReg 0} and left {final.cu} CU"
  let dump : Path.RunDump.Run := {
    index := i, depth := 1, parent := none, tx := 0, version := versionId rc.prog.version
    entryPc := start.pc, textOff := rp.program.textOff, textHash := 0, textWords := rp.program.text.size
    vasAdjust := rp.program.vasAdjust, elf, regs := start.reg.toArray.extract 0 11
    cu := start.cu, heapSize := start.mem.heap.size, stackSize := start.mem.stack.size
    input := start.mem.input.map (fun r => ⟨r.vaddrOffset, r.addressSpaceReserved, r.writable, r.hostBase, r.data⟩)
    sys, status := 0, steps, r0 := final.getReg 0, cuLeft := final.cu
    final := final.mem.input.mapIdx (fun j r => (j, r.data)) }
  let witness ← Token.witness key rc.image rc.prog dump
  unless witness.key == key.encode && witness.ix == ix.data && witness.exitCode == dump.r0 &&
      witness.used.toNat == used && witness.budget.toNat == start.cu && witness.groups.size == 8 &&
      witness.calls.size == sys.size do throw "witness public inputs differ from mapped SVM execution"
  return { rp, t, ix, sr, start, ctx, final, last, out, dump, key, witness }

/-- The same ELF digest as SolanaLiftReplay. -/
private def pinned : ByteArray := ⟨#[
  0x81,0x90,0xd3,0xf7,0xce,0xb6,0xcb,0x7a,0x7a,0x8d,0x89,0x24,0xbf,0xf8,0x9f,0x9f,
  0x61,0x1e,0x15,0xce,0x1f,0x80,0x6f,0x2b,0x62,0x37,0xf3,0x31,0x1a,0x98,0xf6,0x97]⟩

open Receiver

private def checkSample (i : Nat) (s : Sample) : Except String Unit := do
  let k := s.key
  let w := s.witness
  let j : Job := ⟨invoke,env,s.t,s.ix,budget,s.rp.loaded,s.sr⟩
  unless checkCfgKey k s.dump.elf do throw "ELF registration"
  unless publicInputs j k w do throw "initial public inputs"
  unless checkGroups k w do throw "group shape"
  unless checkMemory w.accounts w.memory.toList do throw "Twist"
  let path := (orderRows k w).map (·.region.id)
  unless path == [[0,1,3,7],[0,2,4,7],[0,1,5,7],[0,2,6,7]][i]! do throw s!"unexpected path {path}"
  for a in visits k w do
    unless checkPorts a k w do throw s!"bad port at region {a.region.id}"
    unless gates a do throw s!"unsatisfied SLBC at region {a.region.id}"
  let some table := receive j k w | throw "receiver rejected"
  let z := table path.length
  let o := j.returned z
  unless o.txn = s.out.txn ∧ o.result = s.out.result ∧ o.cu = s.out.cu ∧
      z.observe.getReg 0 = w.exitCode do throw "receiver post-state differs"
  -- Same active rows in reverse storage order must still verify.
  unless (receive j k {w with groups := w.groups.reverse}).isSome do throw "order dependence"
  let some g := w.groups[0]? | throw "no first group"
  let some row := g.lanes[0]? | throw "no entry lane"
  let replaceEntry := fun lanes => {w with groups := w.groups.set! 0 {g with lanes}}
  if (receive j k (replaceEntry #[])).isSome then throw "accepted missing root"
  if (receive j k (replaceEntry #[row,row])).isSome then throw "accepted duplicate root"
  -- Wire 19 is the all-ones constant, outside the continuation.
  if (receive j k (replaceEntry #[row.set! 19 0])).isSome then throw "accepted false SLBC"
  let some (addr,old,new) := w.memory[0]? | throw "missing RAM"
  if (receive j k {w with memory := w.memory.set! 0 (addr,old ^^^ 1,new)}).isSome then
    throw "accepted wrong initial RAM read"
  if (receive j k {w with used := w.used+1}).isSome then throw "accepted wrong CU"
  if (receive j k {w with exitCode := w.exitCode+1}).isSome then throw "accepted wrong r0"
  let some a := w.accounts[0]? | throw "no input"
  let changed := {a with after := a.after.set! 0 (a.after.get! 0 ^^^ 1)}
  if (receive j k {w with accounts := w.accounts.set! 0 changed}).isSome then
    throw "accepted corrupt final byte"
  if let some c := w.calls[0]? then
    if (receive j k {w with calls := #[{c with cost := c.cost+1}]}).isSome then
      throw "accepted wrong call cost"
    let read := {c with reads := #[(0x400000000,ByteArray.mk #[255])]}
    if (receive j k {w with calls := #[read]}).isSome then throw "accepted wrong call read"
    if let some (va,bytes) := c.writes[0]? then
      if (receive j k {w with calls := #[{c with writes := #[]}]}).isSome then
        throw "accepted missing call write"
      let bad := {c with writes := #[(va,bytes.set! 0 (bytes.get! 0 ^^^ 1))]}
      if (receive j k {w with calls := #[bad]}).isSome then throw "accepted corrupt call bytes"

def test (elf : ByteArray) : IO Unit := do
  unless Trjitt.SvmSyscalls.sha256 elf == pinned do throw (IO.userError "unexpected SPL Token ELF")
  for i in [:4] do
    let sample ← match recordCase elf i with
      | .error msg => throw (IO.userError s!"token{i} failed ({msg})")
      | .ok s => pure s
    if let .error msg := checkSample i sample then throw (IO.userError s!"case {i} {msg}")
    let d := sample.dump
    IO.println s!"token{i} regions={d.input.size} steps={d.steps} calls={d.sys.size} r0={d.r0} used={d.cu-d.cuLeft} resize={sample.out.txn.resizeDelta}"

end SolanaLift.Cfg.MappedTest

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "usage: solana-cfg-mapped-test ../programs/spl_token.so")
  SolanaLift.Cfg.MappedTest.test (← IO.FS.readBinFile path)
