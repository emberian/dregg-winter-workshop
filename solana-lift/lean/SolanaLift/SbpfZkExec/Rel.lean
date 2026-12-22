-- SPDX-License-Identifier: AGPL-3.0-or-later
import Trjitt.SvmSyscalls
import PanZk.Zkvm.SbpfWordSys

/-!
# The word machine and trjitt's machine: how their programs and states correspond

`PanZk.Zkvm.SbpfWordSem` is the sBPF machine the execution books compute; `Trjitt.Sbpf` is the
reference machine. This file says when a configuration, a program, a memory and a state of one
stand for those of the other. `SolanaLift.SbpfZkExecRefine` proves that related states step to
related states.
-/

namespace SolanaLift.SbpfZkExec

open PanZk.Zkvm
open Trjitt

set_option autoImplicit false

abbrev Word := SbpfWordSem.Word

/-! ## Instructions -/

def ver : SbpfWordSem.Version → Sbpf.Version
  | .v0 => .v0 | .v1 => .v1 | .v2 => .v2 | .v3 => .v3

def width : SbpfWordSem.MemWidth → Sbpf.MemWidth
  | .b1 => .b1 | .b2 => .b2 | .b4 => .b4 | .b8 => .b8

def aluOp : SbpfWordSem.AluOp → Sbpf.AluOp
  | .add => .add | .sub => .sub | .mul => .mul | .div => .div | .or => .or | .and => .and
  | .lsh => .lsh | .rsh => .rsh | .neg => .neg | .mod => .mod | .xor => .xor | .mov => .mov
  | .arsh => .arsh | .sdiv => .sdiv | .smod => .smod | .uhmul => .uhmul | .shmul => .shmul
  | .hor64 => .hor64

def endianKind : SbpfWordSem.EndianKind → Sbpf.EndianKind
  | .le16 => .le16 | .le32 => .le32 | .le64 => .le64
  | .be16 => .be16 | .be32 => .be32 | .be64 => .be64

def jmpCond : SbpfWordSem.JmpCond → Sbpf.JmpCond
  | .eq => .eq | .gt => .gt | .ge => .ge | .set => .set | .ne => .ne | .sgt => .sgt
  | .sge => .sge | .lt => .lt | .le => .le | .slt => .slt | .sle => .sle

def reg (r : Nat) : Sbpf.Reg := UInt8.ofNat r

/-- The reference machine's instruction for a word-machine instruction. -/
def insn : SbpfWordSem.Insn → Sbpf.Insn
  | .alu64Imm op d i => .alu64Imm (aluOp op) (reg d) (Int32.ofBitVec i)
  | .alu64Reg op d s => .alu64Reg (aluOp op) (reg d) (reg s)
  | .alu32Imm op d i => .alu32Imm (aluOp op) (reg d) (Int32.ofBitVec i)
  | .alu32Reg op d s => .alu32Reg (aluOp op) (reg d) (reg s)
  | .endian k d => .endian (endianKind k) (reg d)
  | .lddw d imm => .lddw (reg d) (UInt64.ofBitVec imm)
  | .ldx w d s o => .ldx (width w) (reg d) (reg s) (Int16.ofBitVec o)
  | .stx w d s o => .stx (width w) (reg d) (reg s) (Int16.ofBitVec o)
  | .stImm w d o i => .stImm (width w) (reg d) (Int16.ofBitVec o) (Int32.ofBitVec i)
  | .ja o => .ja (Int16.ofBitVec o)
  | .jcc64Imm c d o i => .jcc64Imm (jmpCond c) (reg d) (Int16.ofBitVec o) (Int32.ofBitVec i)
  | .jcc64Reg c d s o => .jcc64Reg (jmpCond c) (reg d) (reg s) (Int16.ofBitVec o)
  | .jcc32Imm c d o i => .jcc32Imm (jmpCond c) (reg d) (Int16.ofBitVec o) (Int32.ofBitVec i)
  | .jcc32Reg c d s o => .jcc32Reg (jmpCond c) (reg d) (reg s) (Int16.ofBitVec o)
  | .callImm t => .callImm t.toNat
  | .callSyscall h => .callSyscall (UInt32.ofBitVec h)
  | .callReg r => .callReg (reg r)
  | .exit => .exit

/-! ## Configuration and program -/

/-- The layout a configuration must have for the two memories to agree: region sizes fit their
4 GiB windows, a gapped stack is whole frames, and the read-only data ends below the stack. -/
structure CfgOk (cfg : SbpfWordSem.Cfg) : Prop where
  numSlots : cfg.numSlots.toNat < 2 ^ 32
  budget : cfg.budget.toNat < 2 ^ 63
  stack : (if cfg.gaps then 2 else 1) * cfg.stackLen.toNat ≤ 2 ^ 32
  stack_frames : cfg.gaps = true → cfg.stackLen.toNat % SbpfWordSem.frameSize = 0
  heap : cfg.heapLen.toNat ≤ 2 ^ 32
  input : cfg.inputLen.toNat ≤ 2 ^ 32
  ro : cfg.roVaddr.toNat + cfg.roLen.toNat ≤ SbpfWordSem.stackBase.toNat

/-- The word machine's configuration is the verified program's. -/
structure CfgRel (cfg : SbpfWordSem.Cfg) (prog : Sbpf.VerifiedProgram) : Prop where
  version : prog.version = ver cfg.ver
  numSlots : prog.numSlots = cfg.numSlots.toNat
  insns_size : prog.insns.size = prog.numSlots
  textVaddr : prog.cfg.textVaddr.toBitVec = cfg.textVaddr
  maxCallDepth : prog.cfg.maxCallDepth = SbpfWordSem.maxCallDepth
  stackFrameSize : prog.cfg.stackFrameSize = SbpfWordSem.frameSize
  gaps : prog.cfg.enableStackFrameGaps = cfg.gaps

/-- Slot `pc` of the text, as the word machine reads it. -/
def slotWord (text : ByteArray) (pc : Word) : Word :=
  (Sbpf.readU64LE text (pc.toNat * 8)).toBitVec

/-- The registers an instruction reads or writes. -/
def insnRegs : SbpfWordSem.Insn → List Nat
  | .alu64Imm _ d _ | .alu32Imm _ d _ | .endian _ d | .lddw d _ | .stImm _ d _ _
  | .jcc64Imm _ d _ _ | .jcc32Imm _ d _ _ | .callReg d => [d]
  | .alu64Reg _ d s | .alu32Reg _ d s | .ldx _ d s _ | .stx _ d s _
  | .jcc64Reg _ d s _ | .jcc32Reg _ d s _ => [d, s]
  | .ja _ | .callImm _ | .callSyscall _ | .exit => []

/-- The branch offset of a jump. -/
def jumpOff : SbpfWordSem.Insn → Option (BitVec 16)
  | .ja o | .jcc64Imm _ _ o _ | .jcc64Reg _ _ _ o | .jcc32Imm _ _ o _ | .jcc32Reg _ _ _ o => some o
  | _ => none

/-- What stepping needs of a verified program whose slot words are `code`: a slot the word machine
decodes holds that instruction in the program, its registers are `r0..r10`, and a jump lands on a
slot of the program. `progOk_of_verify` (`SolanaLift.SbpfZkExec.Decode`) proves it of every
program `Trjitt.Sbpf.verifyProgramWithConfig` accepts. -/
structure ProgOk (cfg : SbpfWordSem.Cfg) (code : Word → Word) (prog : Sbpf.VerifiedProgram) :
    Prop where
  decode : ∀ (pc : Word) (i : SbpfWordSem.Insn), pc.toNat < prog.numSlots →
    SbpfWordSem.decode cfg.ver cfg.numSlots pc (code pc) (code (pc + 1#64)) = some i →
    prog.insns[pc.toNat]! = some (insn i)
  regs : ∀ (pc : Word) (i : SbpfWordSem.Insn), pc.toNat < prog.numSlots →
    SbpfWordSem.decode cfg.ver cfg.numSlots pc (code pc) (code (pc + 1#64)) = some i →
    ∀ r ∈ insnRegs i, r ≤ 10
  jump : ∀ (pc : Word) (i : SbpfWordSem.Insn) (o : BitVec 16), pc.toNat < prog.numSlots →
    SbpfWordSem.decode cfg.ver cfg.numSlots pc (code pc) (code (pc + 1#64)) = some i →
    jumpOff i = some o →
    0 ≤ (pc.toNat : Int) + 1 + o.toInt ∧ (pc.toNat : Int) + 1 + o.toInt < prog.numSlots

/-! ## Memory -/

/-- The address of byte `i` of the stack's storage. -/
def stackVaddr (gaps : Bool) (i : Nat) : Word :=
  SbpfWordSem.stackBase +
    BitVec.ofNat 64 (if gaps then i / SbpfWordSem.frameSize * (2 * SbpfWordSem.frameSize) +
      i % SbpfWordSem.frameSize else i)

/-- The reference machine's four regions hold the bytes the word machine has at their addresses.
The three writable regions are writable, and there are no further regions. -/
structure MemRel (cfg : SbpfWordSem.Cfg) (mem ro : SbpfWordSem.Bytes) (m : Sbpf.GuestMem) : Prop where
  stack_vaddr : m.stack.vaddr.toBitVec = SbpfWordSem.stackBase
  stack_size : m.stack.data.size = cfg.stackLen.toNat
  stack_writable : m.stack.writable = true
  stack_bytes : ∀ i, i < m.stack.data.size →
    (m.stack.data.get! i).toBitVec = mem (stackVaddr cfg.gaps i)
  heap_vaddr : m.heap.vaddr.toBitVec = SbpfWordSem.heapBase
  heap_size : m.heap.data.size = cfg.heapLen.toNat
  heap_writable : m.heap.writable = true
  heap_bytes : ∀ i, i < m.heap.data.size →
    (m.heap.data.get! i).toBitVec = mem (SbpfWordSem.heapBase + BitVec.ofNat 64 i)
  input_vaddr : m.input.vaddr.toBitVec = SbpfWordSem.inputBase
  input_size : m.input.data.size = cfg.inputLen.toNat
  input_writable : m.input.writable = true
  input_bytes : ∀ i, i < m.input.data.size →
    (m.input.data.get! i).toBitVec = mem (SbpfWordSem.inputBase + BitVec.ofNat 64 i)
  ro_vaddr : m.rodata.vaddr.toBitVec = cfg.roVaddr
  ro_size : m.rodata.data.size = cfg.roLen.toNat
  ro_bytes : ∀ i, i < m.rodata.data.size →
    (m.rodata.data.get! i).toBitVec = ro (cfg.roVaddr + BitVec.ofNat 64 i)
  ext : m.extRegions = #[]

/-! ## States -/

structure FrameRel (f : SbpfWordSem.Frame) (tf : Sbpf.CallFrame) : Prop where
  r6 : tf.savedR6.toBitVec = f.r6
  r7 : tf.savedR7.toBitVec = f.r7
  r8 : tf.savedR8.toBitVec = f.r8
  r9 : tf.savedR9.toBitVec = f.r9
  r10 : tf.savedR10.toBitVec = f.r10
  retPc : tf.returnPc = f.retPc.toNat

/-- Frame lists of equal length whose frames correspond in order. -/
def FramesRel : List SbpfWordSem.Frame → List Sbpf.CallFrame → Prop
  | [], [] => True
  | f :: fs, tf :: tfs => FrameRel f tf ∧ FramesRel fs tfs
  | _, _ => False

/-- A word-machine state and a reference state stand for each other. The reference machine counts
compute units down from the budget; the word machine counts the units consumed. The reference
machine's frames are outermost first. -/
structure StRel (cfg : SbpfWordSem.Cfg) (ro : SbpfWordSem.Bytes) (s : SbpfWordSem.St)
    (st : Sbpf.VmState) : Prop where
  regs_size : st.regs.size = 11
  regs : ∀ i, i < 11 → (st.regs[i]!).toBitVec = s.regs i
  pc : st.pc = s.pc.toNat
  cu_le : s.cu.toNat ≤ cfg.budget.toNat
  cu : st.cu.toInt = (cfg.budget.toNat : Int) - (s.cu.toNat : Int)
  frames : FramesRel s.frames st.frames.toList.reverse
  mem : MemRel cfg s.mem ro st.mem
  retData : st.returnData.toList.map UInt8.toBitVec = s.retData
  retProg : st.returnProgramId.toList.map UInt8.toBitVec = s.retProg

/-- The bytes of a byte array, as the word machine holds them. -/
def byteList (b : ByteArray) : SbpfWordSem.ByteList := b.toList.map UInt8.toBitVec

/-- The word machine's syscall configuration is the reference handler's. The handler hashes the
slices of `sol_sha256` with its own SHA-256 and the address derivations with `crypto.sha256`; the
word machine has one hash for both. -/
structure SysCfgRel (sc : SbpfWordSem.SysCfg) (c : SvmSyscalls.SyscallCfg) : Prop where
  checkAligned : c.checkAligned = sc.checkAligned
  inputHostBase : c.inputHostBase = sc.inputHostBase
  paramAddrRestrict : c.paramAddrRestrict = sc.paramAddrRestrict
  stackHeight : c.stackHeight.toUInt64.toBitVec = sc.stackHeight
  sysvars : c.sysvars.map (fun kd => (byteList kd.1, byteList kd.2)) = sc.sysvars
  sha256_builtin : ∀ msg : ByteArray, byteList (SvmSyscalls.sha256 msg) = sc.sha256 (byteList msg)
  sha256_crypto : ∀ msg : ByteArray, byteList (c.crypto.sha256 msg) = sc.sha256 (byteList msg)
  onCurve : ∀ h : ByteArray, c.crypto.onCurve h = sc.onCurve (byteList h)

/-- A word-machine syscall is the reference handler's: where the word machine's succeeds, the
handler continues in a related state. -/
def SysRel (cfg : SbpfWordSem.Cfg) (ro : SbpfWordSem.Bytes) (sys : SbpfWordSem.Sys)
    (tsys : Sbpf.SyscallHandler) : Prop :=
  ∀ (h : BitVec 32) (s s' : SbpfWordSem.St) (st : Sbpf.VmState),
    StRel cfg ro s st → sys h s = some s' →
    ∃ st', tsys (UInt32.ofBitVec h) st = .cont st' ∧ StRel cfg ro s' st'

end SolanaLift.SbpfZkExec
