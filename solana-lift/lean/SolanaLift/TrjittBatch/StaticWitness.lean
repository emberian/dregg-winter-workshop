-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.TrjittBatch.Static
import SolanaLift.TrjittBatch.Sound

namespace SolanaLift.TrjittBatch.Emit.Static
open Trjitt Trjitt.Sbpf SolanaLift.Path.RunDump Cfg Cfg.Receiver
set_option autoImplicit false

private def state (v : VmState) (step mem calls : Nat) :=
  #[1,step.toUInt64,mem.toUInt64,calls.toUInt64,1,v.pc.toUInt64,v.frames.size.toUInt64,
    v.cu.toUInt64] ++ (Array.range 11).map fun i => v.getReg i.toUInt8

/-- A transaction snapshot has no VM scratch header. Some SDKs write
the original data length into the reserved u32 just before the pubkey.
Accept the two exact representations and export the one actually executed.
Raw SVMRUN02 records must always match every byte as reported. -/
private def sdkHeader (d : Run) (i : Nat) (before after : ByteArray) : Bool := Id.run do
  unless i % 2 == 0 && i+1 < d.input.size && before.size ≥ 88 do return false
  let n := d.input[i+1]!.data.size.toUInt64
  let mut expected := before
  for j in [:4] do
    expected := expected.set! (before.size-84+j) (n >>> (8*j).toUInt64).toUInt8
  return expected == after

def witness (d : Run) (posted := false) : Except String (Codec.Key × Codec.Witness) := do
  let (im,p) ← program d
  let fp : UInt64 := if p.version.manualStackFrameBump then 0x200040000 else 0x200001000
  unless d.vasAdjust && d.status == 0 && d.entryPc == p.entryPc && d.version == versionId p.version &&
      d.cu < 2^63 && d.cuLeft ≤ d.cu && d.steps ≤ d.cu && d.regs.size ≥ 11 &&
      d.regs.extract 0 11 == #[0,Path.inputBase,d.regs[2]!,0,0,0,0,0,0,0,fp] &&
      !d.input.isEmpty && d.input.size ≤ 130 && d.heapSize ≤ 262144 && d.stackSize ≤ 262144 do
    throw "invalid mapped entry"
  let mut cells ← image d
  let dep ← deploy d.elf im p
  let k := dep.key
  let mut ids := Array.replicate p.numSlots dep.blocks.size
  let mut groups : Array Codec.Group := #[]
  for b in dep.blocks, width in dep.widths do
    ids := ids.set! b.pc groups.size
    groups := groups.push ⟨groups.size,width,#[]⟩
  let mut vm := entryVm im p d
  let mut ops := #[]
  let mut calls : Array Codec.Call := #[]
  let mut halted := false
  let mut count := 0
  for step in [:d.steps] do
    let some id := ids[vm.pc]? | throw "PC outside text"
    let some b := dep.blocks[id]? | throw "invalid continuation"
    let ws := state vm step ops.size calls.size ++ #[ones,0]
    let (r,s) ← (region im p id b (d.sys.getD calls.size default)).run {ws,cells}
    unless decide (k.regions[id]? = some r) do throw "witness changed deployed circuit"
    let g := groups[id]!
    groups := groups.set! id {g with lanes := g.lanes.push s.ws}
    ops := ops ++ s.ops
    cells := s.cells
    for _ in [:b.ticks] do
      if halted then throw "instruction after halt"
      count := count+1
      if let some (some (.callSyscall key)) := p.insns[vm.pc]? then
        let some e := d.sys[calls.size]? | throw "missing syscall"
        unless e.key == key && e.pc == vm.pc && e.cuBefore+1 == vm.cu.toInt.toNat &&
            e.cuAfter ≤ e.cuBefore && e.status == 0 && e.sizes == d.input.map (·.data.size) &&
            e.args == (Array.range 5).map (fun i => vm.getReg (i+1).toUInt8) do
          throw "wrong syscall transcript"
        unless e.changes.isEmpty do throw "variable host writes require span ports"
        calls := calls.push ⟨key.toUInt64,e.args,e.r0,(e.cuBefore-e.cuAfter).toUInt64,#[],#[]⟩
        vm := {vm.setReg 0 e.r0 with pc := vm.pc+1, cu := Int64.ofNat e.cuAfter}
      else
        match R_univ p defaultSyscallHandler vm with
        | .cont t => vm := t
        | .halt .ok t => vm := t; halted := true
        | _ => throw s!"reference fault at {vm.pc}"
    let out := r.next.map fun i => s.ws[i]!
    let expected := state vm (step+1) ops.size calls.size
    unless s.ws[r.haltWire]! == (if halted then 1 else 0) &&
        (if halted then out.extract 1 5 == expected.extract 1 5 &&
          out.extract 6 9 == expected.extract 6 9 else out == expected) do
      throw s!"block at {b.pc} disagrees with step semantics"
    if halted then break
  unless halted && count == d.steps && calls.size == d.sys.size do throw "incomplete run"
  let errors := check d vm .ok
  unless errors.isEmpty do throw (String.intercalate ", " errors)
  let mut accounts := #[]
  let mut final := d.input.map (·.data)
  let mut seen : Std.HashSet Nat := {}
  for (i,data) in d.final do
    unless i < d.input.size && !seen.contains i do throw "invalid final region index"
    seen := seen.insert i
    final := final.set! i data
  let actual := #[vm.mem.input] ++ vm.mem.extRegions
  unless actual.size == final.size do throw "wrong final region count"
  for r in d.input, after in final, m in actual, i in [:actual.size] do
    unless m.data == after || (posted && r.data == after && sdkHeader d i after m.data) do
      let atByte := (List.range (min m.data.size after.size)).find? (fun i => m.data[i]! != after[i]!)
      throw s!"mapping at {r.off} differs from execution at byte {atByte}"
    unless r.data.size == m.data.size && (r.writable || r.data == m.data) do throw "invalid final window"
    accounts := accounts.push (Codec.Account.mk (Path.inputBase+r.off.toUInt64) r.writable r.data m.data)
  let tail := d.input.back!
  let mut ix := ByteArray.empty
  if d.regs[2]! ≥ Path.inputBase + tail.off.toUInt64 + 8 then
    let start := d.regs[2]!.toNat - Path.inputBase.toNat - tail.off
    if start+32 ≤ tail.data.size && (readU64LE tail.data (start-8)).toNat + start+32 == tail.data.size then
      ix := tail.data.extract start (tail.data.size-32)
  else if d.regs[2]! == 0 && tail.data.size ≥ 48 then
    -- Direct serialization ends with the last rent epoch, the data
    -- length, the instruction data, then the program id.
    let len := (readU64LE tail.data 8).toNat
    if 16 + len + 32 == tail.data.size then ix := tail.data.extract 16 (16+len)
  return (k,⟨k.encode,d.cu.toUInt64,(d.cu-d.cuLeft).toUInt64,d.r0,d.heapSize.toUInt64,d.regs[2]!,
    ix,accounts,calls,ops,groups⟩)

/-- The verifier takes a deployment and a decoded W1. No key argument. -/
def receiveDeployment (elf : ByteArray) (j : Job) (w : Codec.Witness) :
    Option (Codec.Key × Table) := do
  let k ← (compileProgramKey elf).toOption
  let t ← receive j k w
  return (k,t)

variable {elf : ByteArray} {j : Job} {w : Codec.Witness} {k : Codec.Key} {t : Table}

theorem pinned (h : receiveDeployment elf j w = some (k,t)) :
    (compileProgramKey elf).toOption = some k ∧ receive j k w = some t := by
  unfold receiveDeployment at h
  obtain ⟨a,ha,b⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨c,hc,r⟩ := Option.bind_eq_some_iff.mp b
  cases r
  exact ⟨ha,hc⟩

theorem sound (mapped : Path.Mapped j.env.features)
    (load : Svm.Elf.load (Svm.Elf.configFor j.env.features false) k.elf = .ok j.loaded)
    (valid : j.loaded.valid j.env.features false = true)
    (ser : Svm.serializeParameters (.ofFeatures j.env.features) j.txn j.ix false = .ok j.sr)
    (h : receiveDeployment elf j w = some (k,t)) :
    w.key = k.encode ∧ Execution j k w t (orderRows k w) (t (visits k w).length) := by
  have acc := receive_accepted mapped load valid ser (pinned h).2
  exact ⟨acc.groups.1,acc.execution⟩

#tooth altered_region :
    ∀ {elf : ByteArray} {j : Job} {w : Codec.Witness} {k k' : Codec.Key} {t : Table} (i : Nat),
      (compileProgramKey elf).toOption = some k → k.regions[i]? ≠ k'.regions[i]? →
      receiveDeployment elf j w ≠ some (k',t) := by
  intro elf j w k k' t i base diff h
  have eq := Option.some.inj (base.symm.trans (pinned h).1)
  exact diff (eq ▸ rfl)

#tooth skipped_branch_or_store :
    ∀ {elf : ByteArray} {j : Job} {w : Codec.Witness} {k : Codec.Key} {t : Table},
      Path.Mapped j.env.features →
      Svm.Elf.load (Svm.Elf.configFor j.env.features false) k.elf = .ok j.loaded →
      j.loaded.valid j.env.features false = true →
      Svm.serializeParameters (.ofFeatures j.env.features) j.txn j.ix false = .ok j.sr →
      (∃ a ∈ visits k w, let u := t (stamp a.src)
        let z := t (stamp a.out)
        ¬ Segment j.program j.handler (relocated j.program a) u.observe u.ctx (a.calls w)
          a.halt z.observe z.ctx) →
      receiveDeployment elf j w ≠ some (k,t) := by
  rintro elf j w k t m l v s ⟨a,ha,bad⟩ ok
  have e := (sound m l v s ok).2
  exact bad (e.issued a (e.ordered.mem_iff.mp ha)).2.2.1

/-- A store omitted from the public output cannot be hidden by changing
the visit order, auxiliary cuts or RAM words. Use the installed SVM run,
independent of the witness, to identify the terminal memory. -/
#tooth changed_post_image :
    ∀ {elf : ByteArray} {j : Job} {w : Codec.Witness} {k : Codec.Key} {t : Table}
      {v : Svm.VmState} {ctx : Svm.InvokeCtx},
      Path.Mapped j.env.features →
      Svm.Elf.load (Svm.Elf.configFor j.env.features false) k.elf = .ok j.loaded →
      j.loaded.valid j.env.features false = true →
      Svm.serializeParameters (.ofFeatures j.env.features) j.txn j.ix false = .ok j.sr →
      Svm.run j.program j.handler j.start j.context = .exit v ctx →
      ¬ Image w true v.mem → receiveDeployment elf j w ≠ some (k,t) := by
  intro elf j w k t v ctx mapped load valid ser run bad ok
  have e := (sound mapped load valid ser ok).2
  have same := congrArg Svm.Outcome.vm (run.symm.trans e.run)
  change v = (t (visits k w).length).observe at same
  rw [same] at bad
  exact bad e.ended.accounts

#assert_std_axioms pinned sound altered_region skipped_branch_or_store changed_post_image
end SolanaLift.TrjittBatch.Emit.Static
