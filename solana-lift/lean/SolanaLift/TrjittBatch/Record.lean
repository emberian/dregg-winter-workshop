-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.TrjittBatch.Admit

/-! Generate an invocation from the runtime's own state for fixed mappings.
Keep the full VM byte changes of each installed handler, in issue order.
The receiver separately checks each record by executing the handler. -/
namespace SolanaLift.TrjittBatch
open Svm Cfg Cfg.Receiver
set_option autoImplicit false

private abbrev Changes := Array (UInt64 × ByteArray)

private def delta (base : UInt64) (a b : ByteArray) (dst : Changes) : Except String Changes := do
  if a == b then return dst
  unless a.size == b.size do throw "mapping changed size"
  let mut out := dst
  let mut first := 0
  for i in [:b.size] do
    if a[i]! == b[i]! then
      if first < i then out := out.push (base + first.toUInt64,b.extract first i)
      first := i+1
  if first < b.size then out := out.push (base + first.toUInt64,b.extract first b.size)
  return out

private def callRecord (key : UInt32) (pc : Nat) (a b : VmState) :
    Except String Path.RunDump.Sys := do
  let args := #[a.getReg 1,a.getReg 2,a.getReg 3,a.getReg 4,a.getReg 5]
  unless a.mem.input.size == b.mem.input.size && a.mem.rodata == b.mem.rodata do
    throw "handler changed program image or mapping count"
  let mut changes ← delta 0x200000000 a.mem.stack b.mem.stack #[]
  changes ← delta 0x300000000 a.mem.heap b.mem.heap changes
  for r in a.mem.input, s in b.mem.input do
    unless r.vaddrOffset == s.vaddrOffset && r.writable == s.writable do
      throw "handler changed address or permissions"
    changes ← delta (Path.inputBase+r.vaddrOffset.toUInt64) r.data s.data changes
  return {key,pc,args,cuBefore := a.cu,cuAfter := b.cu,r0 := b.getReg 0
          status := 0,callee := none,changes,sizes := b.mem.input.map (·.data.size)}

private def collect (j : Job) :
    Nat → VmState → InvokeCtx → Array Path.RunDump.Sys → Nat →
      Except String (VmState × Array Path.RunDump.Sys × Nat)
  | 0, _, _, _, _ => .error "meter exhausted"
  | fuel+1, v, x, sys, count => do
    match Svm.step j.program v with
    | .fault f _ => throw s!"fault at {v.pc}: {repr f}"
    | .exit w => return (w,sys,count+1)
    | .next w => collect j fuel w x sys (count+1)
    | .syscall key a =>
      let reply := j.handler key a x
      let .ok () := reply.status | throw s!"handler failed at {v.pc}: handler status"
      let b := {reply.vm with cu := min reply.vm.cu a.cu}
      let call ← callRecord key v.pc a b
      collect j fuel b reply.env (sys.push call) (count+1)

/-- From a runtime invocation to an admitted, compiled witness. Requires
the loader to accept the deployment in the current feature set. -/
def fromRuntime (invoke : Invoker) (env : ExecEnv) (txn : TxnCtx)
    (ix : InstrInfo) (cu : Nat) (elf : ByteArray) : Except String Admitted := do
  let .ok loaded := Elf.load (Elf.configFor env.features false) elf | throw "loader refused"
  unless loaded.valid env.features false do throw "runtime program verifier refused"
  let .ok sr := serializeParameters (.ofFeatures env.features) txn ix false
    | throw "runtime serializer refused"
  let j : Job := ⟨invoke,env,txn,ix,cu,loaded,sr⟩
  let start := j.start
  let (z,sys,steps) ← collect j (start.cu+1) start j.context #[] 0
  let d : Path.RunDump.Run := {
    index := 0,depth := 1,parent := none,tx := 0,version := (elf.get! 48).toNat
    entryPc := start.pc,textOff := j.program.textOff,textHash := 0,textWords := j.program.text.size
    vasAdjust := j.program.vasAdjust,elf,regs := start.reg.toArray.extract 0 11
    cu := start.cu,heapSize := start.mem.heap.size,stackSize := start.mem.stack.size
    input := start.mem.input.map fun r => ⟨r.vaddrOffset,r.addressSpaceReserved,r.writable,r.hostBase,r.data⟩
    sys,status := 0,steps,r0 := z.getReg 0,cuLeft := z.cu
    final := z.mem.input.mapIdx fun i r => (i,r.data) }
  admit invoke env txn ix cu elf d

end SolanaLift.TrjittBatch
