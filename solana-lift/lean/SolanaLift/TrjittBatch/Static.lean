-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.TrjittBatch.StaticMemory
import SolanaLift.TrjittBatch.Fused
import SolanaLift.Cfg.Superblock

/-! Deployment owns the decoded instruction schedule and every port. A
block boundary publishes *all* registers, even those dead in optimized
code. Keep packed operations only where their architectural effects at
the cut agree. Interior entries use the one-step residual schedule. -/
namespace SolanaLift.TrjittBatch.Emit.Static
open Trjitt Trjitt.Sbpf Trjitt.Ir Trjitt.Backend SolanaLift.Path.RunDump
open Dsig.Compiler.SlabCircuit Cfg
set_option autoImplicit false

structure Block where
  pc : Nat
  cold : Bool
  ops : Array (Nat × IrOpView)
  ticks : Nat
  deriving Inhabited

private def block (p : VerifiedProgram) (ir : PackedIrProg) (pc : Nat) (first : Insn) :
    Block := Id.run do
  let some (some id) := p.pcToBlock[pc]? | return ⟨pc,true,#[(pc,.ofInsn first)],1⟩
  let b := p.blocks[id]!
  let rows := (rowsAt p b.endPc b.insnCount b.startPc).toArray
  let mut ops := #[]
  let mut skip := false
  for i in [:rows.size] do
    if skip then
      skip := false
      continue
    let r := rows[i]!
    let raw := IrOpView.ofInsn r.op
    let hot := lowerOp (ir.getSlot r.pc)
    if let .fusedCmpBranch small imm o c d s off x y := hot then
      if fusedWritesDst o && IrOpView.fusedAluView small imm o d s x == raw &&
          i+1 < rows.size && rows[i+1]!.pc == r.pc+1 && hot.slotSpan == 2 &&
          IrOpView.fusedJccView small c d off y == .ofInsn rows[i+1]!.op then
        ops := ops.push (r.pc,hot)
        skip := true
        continue
    ops := ops.push (r.pc,if hot == raw then hot else raw)
  return ⟨pc,false,ops,rows.size⟩

def schedule (im : LoadedElf) (p : VerifiedProgram) : Array Block := Id.run do
  let ir := FusedPipeline.optimizePackedFusedFull.run (liftVerifiedProgramWithRaw p im.text)
  let mut blocks := #[]
  for pc in [:p.numSlots] do
    if let some insn := p.insns[pc]! then
      blocks := blocks.push (block p ir pc insn)
  return blocks

private def callFrame (p : VerifiedProgram) (ret : Nat) : M Nat := do
  let depth ← add 6 0 true
  eq (← ltWire depth (← lit p.cfg.maxCallDepth.toUInt64)) 0
  let _ ← frameCell 6 0 0 (some (← lit ret.toUInt64))
  for i in [:5] do
    let _ ← frameCell 6 (i+1) 0 (some (← reg (6+i).toUInt8))
  put 10 (← add (← reg 10) (← lit (callFrameBump p.version p.cfg)))
  return depth

private def jump (pc : Nat) (off : Int16) (small : Bool) (c : JmpCond) (a b : Nat) : M Nat := do
  selectWire (← test small c a b) (← lit (jumpTargetPc pc off).toUInt64) (← lit (pc+1).toUInt64)

/-- The instruction vector is fixed by deployment. Computed jumps use
the guest address minus the deployed text base, truncated to slots. -/
def region (im : LoadedElf) (p : VerifiedProgram) (id : Nat) (b : Block)
    (sys : Sys := default) : M Codec.Region := do
  unless !b.ops.isEmpty && b.ticks > 0 do throw "empty block"
  eq 5 (← lit b.pc.toUInt64)
  let step ← add 1 0 true
  let mut left ← sub 7 (← lit b.ticks.toUInt64) true
  let mut depth := 6
  let mut calls := 3
  let mut halt := 20
  let mut pcOut := 5
  let imm (x : Int32) := lit (sext32To64 x)
  for (pc,op) in b.ops do
    fetch im pc op.slotSpan
    pcOut ← lit (pc+op.slotSpan).toUInt64
    match op with
    | .alu64Imm o d x => put d (← alu p.version false true o (← reg d) (← imm x))
    | .alu64Reg o d r => put d (← alu p.version false false o (← reg d) (← reg r))
    | .alu32Imm o d x => put d (← alu p.version true true o (← reg d) (← imm x))
    | .alu32Reg o d r => put d (← alu p.version true false o (← reg d) (← reg r))
    | .lddw d x => put d (← lit x)
    | .endian k d => put d (← endian k (← reg d))
    | .ldx w d r off => put d (← access im r off w)
    | .stx w d r off => let _ ← access im d off w (some (← reg r))
    | .stImm w d off x => let _ ← access im d off w (some (← imm x))
    | .ja off => pcOut ← lit (jumpTargetPc pc off).toUInt64
    | .jcc64Imm c d off x => pcOut ← jump pc off false c (← reg d) (← imm x)
    | .jcc64Reg c d r off => pcOut ← jump pc off false c (← reg d) (← reg r)
    | .jcc32Imm c d off x => pcOut ← jump pc off true c (← reg d) (← imm x)
    | .jcc32Reg c d r off => pcOut ← jump pc off true c (← reg d) (← reg r)
    | .fusedCmpBranch small isImm o c d r off x y =>
      let rhs ← if isImm then imm x else reg r
      let z ← alu p.version small isImm o (← reg d) rhs
      put d z
      pcOut ← jump (pc+1) off small c z (← imm y)
    | .callImm target =>
      pcOut ← lit target.toUInt64
      depth ← callFrame p (pc+1)
    | .callReg r =>
      let off ← sub (← reg r) (← lit p.cfg.textVaddr) true
      pcOut ← linear (.shift off (.srl 3))
      depth ← callFrame p (pc+1)
    | .exit =>
      halt ← isZero 6
      let more ← sub 0 halt true
      depth ← sub 6 more true
      pcOut ← frameCell depth 0 more none
      for i in [:5] do
        let d := (6+i).toUInt8
        put d (← selectWire more (← frameCell depth (i+1) more none) (← reg d))
    | .callSyscall k =>
      unless sys.cuAfter ≤ sys.cuBefore || (← get).template do throw "syscall cu underflow"
      let key ← lit k.toUInt64
      let args := (← get).regs.extract 1 6
      let r ← wire sys.r0
      let cost ← wire (sys.cuBefore-sys.cuAfter).toUInt64
      let callIdx := calls
      calls ← add calls 0 true
      left ← sub left cost true
      modify fun s => {s with call := s.call.push (#[0,callIdx,key] ++ args ++ #[r,cost])}
      put 0 r
    | _ => throw "unexpanded packed operation"
  let cont ← sub 0 halt true
  let s ← get
  unless bounded s && (s.template || valid s) do throw s!"invalid gates at {b.pc}"
  return {id, kind := if b.cold then 1 else 0, pc := b.pc.toUInt64, insnCount := b.ticks
          slbc := encodeSlabCircuitSlbc (circuit s), entry := Array.range 19
          next := #[cont,step,s.cursor,calls,4,pcOut,depth,left] ++ s.regs
          text := s.text, ro := s.roPorts, stack := s.stackPorts, heap := s.heapPorts
          input := s.mapped, access := s.access, call := s.call
          haltWire := halt, exitWire := s.regs[0]!}

structure Deployment where
  key : Codec.Key
  blocks : Array Block
  widths : Array Nat

def deploy (elf : ByteArray) (im : LoadedElf) (p : VerifiedProgram) : Except String Deployment := do
  let blocks := schedule im p
  let mut regions := #[]
  let mut widths := #[]
  for b in blocks do
    let (r,s) ← (region im p regions.size b).run
      {ws := #[1] ++ Array.replicate 18 0 ++ #[ones,0], template := true}
    regions := regions.push r
    widths := widths.push s.ws.size
  let key : Codec.Key := {
    elf, version := versionId p.version, entryPc := p.entryPc.toUInt64
    text := (Array.range p.numSlots).map fun i => readU64LE im.text (8*i)
    rodataVaddr := if p.version.lowerRodataVaddr then 0 else im.rodataVaddr
    rodata := im.rodata, regions}
  return ⟨key,blocks,widths⟩

end SolanaLift.TrjittBatch.Emit.Static

namespace SolanaLift.TrjittBatch.Emit
open Trjitt.Sbpf Cfg

/-- LoadedElf discards the original bytes required by the K1 envelope.
Always reparse and reverify the receiver's deployment, never a supplied
program or the ELF field of the witness. -/
def compileProgramKey (elf : ByteArray) : Except String Codec.Key := do
  let .ok im := parseElf elf | throw "ELF relocation failed"
  let .ok p := verifyProgramWithConfig im.version im.text im.entryPc (AgaveConfig.forElf im true)
    | throw "program verification failed"
  return (← Static.deploy elf im p).key

end SolanaLift.TrjittBatch.Emit
