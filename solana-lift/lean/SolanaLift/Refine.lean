import Trjitt.SbpfSem
import Svm.Spec.Sbpf.Vm

/-!
# trjitt's sBPF machine refines the `Svm` interpreter

Two Lean models of the sBPF virtual machine exist. trjitt lifts program
logic out of bytecode against its own `Trjitt.Sbpf.stepInsn` and `runFuel`.
`Svm` (asymmetric-research/lean-svm) is the executable specification of the
whole Solana runtime, conformance-tested against Firedancer's vectors:
`Svm.step` and `Svm.run` sit under its `bpfExecute`, `executeTxn` and block
replay. This module states what corresponds to what between the two
machines, so that a run trjitt proves is a run of the runtime's interpreter.

## The correspondence

* **Program** (`ProgRel`). trjitt decodes once into `VerifiedProgram.insns`,
  with internal calls resolved to a target pc and a two-word `lddw` folded
  into one instruction. `Svm.Program` keeps instruction words and decodes at
  each step, resolving a call by syscall key, the entrypoint key or the
  inverse pc hash. The two loaders also leave different words at an internal
  call (trjitt keeps the relative form, `Svm` the hashed one), so the
  relation is instruction by instruction (`Lifts`), not equality of text.
* **Registers**: trjitt's eleven are `Svm`'s first eleven of sixteen.
* **Compute meter**: `Svm` counts in `Nat`, trjitt in `Int64`; they agree
  below `2^63`. Both charge one unit before each instruction.
* **Call frames**: trjitt stores the return pc, `Svm` the pc of the call.
* **Memory** (`MemRel`). trjitt has four flat regions and the further input
  regions `extRegions`, found by address range. `Svm` selects a region by the
  top 32 address bits, and an input sub-region by its reserved address range
  (`Svm.Memory.inputIdx`). trjitt's stack, heap and rodata are windows of the
  `Svm` buffers of the same kind, possibly shorter (trjitt's harness allocates
  a 4096-byte stack for a program without internal calls, the runtime always
  64 frames). trjitt's input regions, `input` then `extRegions` (`inputAt`),
  are the `Svm` input regions one by one (`InputRel`: address offset, bytes,
  writability, reserved size), which lie in order. A copied input is one
  region; with `virtual_address_space_adjustments` each account has a
  metadata region and a data region.
* **Syscalls**. `Svm.step` reports a syscall with the state the handler is
  to act on, and trjitt's `stepInsn` hands its handler the same state
  (`SyscallRefines`). What the handlers do is a hypothesis of the run
  statement (`HandlerRel`).

## What is claimed, and where it is proved

Forward simulation of every trjitt step that continues or exits
(`StepRefines`, proved as `stepRefines` in `SolanaLift.Refine.Step`, with
the memory half in `SolanaLift.Refine.Mem` and the arithmetic in
`SolanaLift.Refine.Ops`), of a syscall instruction (`syscallRefines`), and
of every run that halts with `.ok` (`RunRefines`, proved as `runRefines` in
`SolanaLift.Refine.Run`). A program that returns an error code exits
normally with `r0 ≠ 0`, so failed instructions are covered. The faults that
do not depend on memory are matched too: compute exhaustion, division, call
depth, running past the text.

What remains a hypothesis: `ProgRel` (the two loaders produced the same
program) and `HandlerRel` (the syscall handlers agree).

## What is not claimed

* That a trjitt access violation is an `Svm` access violation. trjitt
  faults on more accesses: on a shorter stack, below `rodataVaddr`, and, on
  a gapped stack, on an access that begins in a frame and runs past its end
  (`MemRegion.offsetOfGapped`; Agave's `vm_to_host` and `Svm.Memory.translate`
  allow it). Exact agreement needs equal buffers and that rule changed in
  trjitt.
* A store past the end of a writable account region. With
  `virtual_address_space_adjustments` the runtime grows the region inside its
  reserved range (`Svm.Memory.growForWrite`); trjitt's `storeExtRegions`
  faults. A store trjitt completes lies inside its region, where the runtime
  grows nothing (`growForWrite_of_translate`), so every trjitt run that halts
  with `.ok` is still an `Svm` run; a run whose program grows an account in
  place has no trjitt counterpart.
* Syscalls whose result depends on the host environment (CPI, sysvars,
  return data): trjitt's `SyscallHandler` is a function of the machine state
  alone, so `HandlerRel` can only be met by handlers that ignore `Svm`'s
  environment.
-/

namespace SolanaLift.Refine
open Trjitt

set_option autoImplicit false

/-! ## Instructions -/

def version : Sbpf.Version → Svm.SbpfVersion
  | .v0 => .v0 | .v1 => .v1 | .v2 => .v2 | .v3 => .v3

/-- Registers `r0` to `r10`. -/
def reg (r : Sbpf.Reg) : Option Svm.Reg :=
  if h : r.toNat < 11 then some ⟨r.toNat, by omega⟩ else none

def memSz : Sbpf.MemWidth → Svm.MemSz
  | .b1 => .b | .b2 => .h | .b4 => .w | .b8 => .q

def cond : Sbpf.JmpCond → Svm.Cond
  | .eq => .eq | .gt => .gt | .ge => .ge | .set => .set | .ne => .ne | .sgt => .sgt
  | .sge => .sge | .lt => .lt | .le => .le | .slt => .slt | .sle => .sle

/-- `(big, bits)` of an endianness conversion. -/
def endian : Sbpf.EndianKind → Bool × Svm.U32
  | .le16 => (false, 16) | .le32 => (false, 32) | .le64 => (false, 64)
  | .be16 => (true, 16) | .be32 => (true, 32) | .be64 => (true, 64)

/-- trjitt's one ALU class as `Svm`'s legacy, negation, product-quotient and
    `hor64` classes. In sBPF v2 `mul`, `div` and `mod` are the product-quotient
    forms. The high multiplies and `hor64` exist only at 64 bits: trjitt's
    `evalAlu32` halts on them and `Svm` has no such instruction. -/
def alu (v : Sbpf.Version) (w : Svm.Width) (op : Sbpf.AluOp) (d : Svm.Reg) (src : Svm.Operand) :
    Option Svm.Instr :=
  let legacy (o : Svm.AluOp) : Option Svm.Instr := some (.alu w o d src)
  let pqr (o : Svm.PqrOp) : Option Svm.Instr := some (.pqr w o d src)
  match op, w with
  | .add, _ => legacy .add | .sub, _ => legacy .sub | .or, _ => legacy .or
  | .and, _ => legacy .and | .lsh, _ => legacy .lsh | .rsh, _ => legacy .rsh
  | .xor, _ => legacy .xor | .mov, _ => legacy .mov | .arsh, _ => legacy .arsh
  | .mul, _ => if v.enablePqr then pqr .lmul else legacy .mul
  | .div, _ => if v.enablePqr then pqr .udiv else legacy .div
  | .mod, _ => if v.enablePqr then pqr .urem else legacy .mod
  | .sdiv, _ => pqr .sdiv | .smod, _ => pqr .srem
  | .uhmul, .w64 => pqr .uhmul | .shmul, .w64 => pqr .shmul
  | .uhmul, .w32 => none | .shmul, .w32 => none
  | .neg, _ => some (.neg w d)
  | .hor64, .w64 => match src with
    | .imm i => some (.hor64 d i)
    | .reg _ => none
  | .hor64, .w32 => none

/-- A relative jump from `pc` by `off` lands on a pc. trjitt computes the
    target in `Int`, `Svm` in wrapping 64-bit arithmetic. -/
def Lands (pc : Nat) (off : Int16) : Prop := 0 ≤ (pc : Int) + 1 + off.toInt

/-- The `Svm` call instruction `call src imm` at `pc` is an internal call to
    `tgt`, as `Svm.exec` resolves it. -/
def CallsTo (p : Svm.Program) (pc : Nat) (src : Svm.Reg) (imm : Svm.U32) (tgt : Nat) : Prop :=
  if p.version.staticSyscalls then
    src.val = 1 ∧ (pc : Int) + imm.toInt32.toInt + 1 = tgt ∧ tgt < p.text.size
  else
    p.isSyscall imm = false ∧
      ((imm = Svm.entrypointKey ∧ tgt = p.entryPc) ∨
       (imm ≠ Svm.entrypointKey ∧ (Svm.pchashInverse imm).toNat = tgt ∧ tgt < p.text.size ∧
          p.isCalldest tgt = true))

/-- trjitt instruction `i` at `pc` is `Svm` instruction `x` of program `p`. -/
def Lifts (prog : Sbpf.VerifiedProgram) (p : Svm.Program) (pc : Nat) (i : Sbpf.Insn)
    (x : Svm.Instr) : Prop :=
  match i with
  | .alu64Imm op d imm => ∃ d', reg d = some d' ∧
      alu prog.version .w64 op d' (.imm imm.toUInt32) = some x
  | .alu64Reg op d s => ∃ d' s', reg d = some d' ∧ reg s = some s' ∧
      alu prog.version .w64 op d' (.reg s') = some x
  | .alu32Imm op d imm => ∃ d', reg d = some d' ∧
      alu prog.version .w32 op d' (.imm imm.toUInt32) = some x
  | .alu32Reg op d s => ∃ d' s', reg d = some d' ∧ reg s = some s' ∧
      alu prog.version .w32 op d' (.reg s') = some x
  | .endian k d => ∃ d', reg d = some d' ∧ x = .endian (endian k).1 d' (endian k).2
  | .lddw d imm => ∃ d' lo w2, reg d = some d' ∧ x = .lddw d' lo ∧ p.text[pc + 1]? = some w2 ∧
      imm = Svm.zx32 lo ||| (Svm.zx32 (Svm.RawInstr.ofWord w2).imm <<< 32)
  | .ldx w d s off => ∃ d' s', reg d = some d' ∧ reg s = some s' ∧
      x = .load (memSz w) d' s' off.toUInt16
  | .stx w d s off => ∃ d' s', reg d = some d' ∧ reg s = some s' ∧
      x = .store (memSz w) d' off.toUInt16 (.reg s')
  | .stImm w d off imm => ∃ d', reg d = some d' ∧
      x = .store (memSz w) d' off.toUInt16 (.imm imm.toUInt32)
  | .ja off => x = .ja off.toUInt16 ∧ Lands pc off
  | .jcc64Imm c d off imm => ∃ d', reg d = some d' ∧ Lands pc off ∧
      x = .jmp .w64 (cond c) d' (.imm imm.toUInt32) off.toUInt16
  | .jcc64Reg c d s off => ∃ d' s', reg d = some d' ∧ reg s = some s' ∧ Lands pc off ∧
      x = .jmp .w64 (cond c) d' (.reg s') off.toUInt16
  | .jcc32Imm c d off imm => ∃ d', reg d = some d' ∧ Lands pc off ∧
      x = .jmp .w32 (cond c) d' (.imm imm.toUInt32) off.toUInt16
  | .jcc32Reg c d s off => ∃ d' s', reg d = some d' ∧ reg s = some s' ∧ Lands pc off ∧
      x = .jmp .w32 (cond c) d' (.reg s') off.toUInt16
  /- A target outside the text is trjitt's encoding of a call the verifier
     accepts and the interpreter rejects; `stepInsn` halts on it. -/
  | .callImm tgt => prog.numSlots ≤ tgt ∨ ∃ src imm, x = .call src imm ∧ CallsTo p pc src imm tgt
  | .callSyscall key => ∃ src, x = .call src key ∧ p.isSyscall key = true ∧
      (p.version.staticSyscalls = true → src.val = 0)
  | .callReg r => ∃ d s imm, x = .callx d s imm ∧ r.toNat < 10 ∧
      r.toNat = (if p.version.callxUsesSrcReg then s.val
                 else if p.version.callxUsesDstReg then d.val else imm.toNat % 16)
  | .exit => x = .exit

/-- The two loaders produced the same program.

    Discharged, for one ELF, by evaluating both loaders on it and checking
    `lifts` slot by slot; for every ELF, by a theorem relating
    `Trjitt.Sbpf.parseElf` and `verifyProgram` to `Svm.Elf.load`. Neither
    exists yet. -/
structure ProgRel (prog : Sbpf.VerifiedProgram) (p : Svm.Program) : Prop where
  version : p.version = version prog.version
  size : prog.insns.size = prog.numSlots
  slots : p.text.size = prog.numSlots
  entry : p.entryPc = prog.entryPc
  depth : prog.cfg.maxCallDepth = Svm.maxCallDepth
  bump : Sbpf.callFrameBump prog.version prog.cfg = UInt64.ofNat p.stackBump
  gaps : prog.cfg.enableStackFrameGaps = p.stackGaps
  frame : prog.cfg.stackFrameSize = Svm.stackFrameSize
  /-- `callx` targets: the text starts `textOff` bytes into region 1 and ends inside it. -/
  textVaddr : prog.cfg.textVaddr = 0x100000000 + UInt64.ofNat p.textOff
  textEnd : p.textOff + 8 * prog.numSlots ≤ 2 ^ 32
  lifts : ∀ pc i, prog.insns[pc]? = some (some i) → ∃ x, p.instrAt pc = some x ∧ Lifts prog p pc i x

/-! ## States -/

/-- Region `r` of trjitt's memory shows bytes `k ..< k + r.data.size` of the
    `Svm` buffer `b`, whose first byte is at address `base`. -/
structure Window (r : Sbpf.MemRegion) (base : UInt64) (k : Nat) (b : ByteArray) : Prop where
  vaddr : r.vaddr = base + UInt64.ofNat k
  fits : k + r.data.size ≤ b.size
  small : b.size ≤ 2 ^ 32
  bytes : ∀ i, i < r.data.size → r.data.get! i = b.get! (k + i)

/-- trjitt's input regions in the runtime's order: `input`, then `extRegions`. -/
def inputAt (j : Sbpf.GuestMem) (i : Nat) : Sbpf.MemRegion :=
  if i = 0 then j.input else j.extRegions[i - 1]!

/-- trjitt's input region `r` is the runtime's input region `x`: at the address of its
    offset in the input region, with its bytes and writability, its bytes inside the address
    space reserved for it and inside the input region's 4 GiB. -/
structure InputRel (r : Sbpf.MemRegion) (x : Svm.InputRegion) : Prop where
  vaddr : r.vaddr = Svm.inputRegionStart + UInt64.ofNat x.vaddrOffset
  data : r.data = x.data
  writable : r.writable = x.writable
  reserved : x.data.size ≤ x.addressSpaceReserved
  small : x.vaddrOffset + x.data.size ≤ 2 ^ 32

structure MemRel (cfg : Svm.MemCfg) (j : Sbpf.GuestMem) (s : Svm.Memory) : Prop where
  rodata : ∃ k, Window j.rodata (if cfg.lowerRodata then 0 else 0x100000000) k s.rodata
  stack : Window j.stack Svm.stackRegionStart 0 s.stack
  stackWritable : j.stack.writable = true
  /-- The runtime's stack is `Svm.stackMax` = 256 KiB; this bound keeps a gapped
      virtual stack address inside region 2. -/
  stackSmall : s.stack.size ≤ 2 ^ 31
  heap : Window j.heap 0x300000000 0 s.heap
  heapWritable : j.heap.writable = true
  /-- One runtime input region per trjitt input region: `input`, then each of `extRegions`
      (one region for a copied input; a metadata region and a data region per account with
      `virtual_address_space_adjustments`). -/
  count : s.input.size = j.extRegions.size + 1
  /-- Region by region, trjitt's input regions are the runtime's. -/
  input : ∀ i (h : i < s.input.size), InputRel (inputAt j i) s.input[i]
  /-- The runtime's input regions lie in order: each one's reserved address range ends before
      any later region starts (the serializer lays them end to end). -/
  ordered : ∀ i k (hik : i < k) (hk : k < s.input.size),
    (s.input[i]'(Nat.lt_trans hik hk)).vaddrOffset +
      (s.input[i]'(Nat.lt_trans hik hk)).addressSpaceReserved ≤ s.input[k].vaddrOffset
  inputVaddr : j.input.vaddr = Svm.inputRegionStart

/-- **A copied input is one region.** The runtime without
    `virtual_address_space_adjustments` maps the serialized input as one writable region at
    offset 0; trjitt's flat `input` region showing exactly its bytes, with no further regions,
    is related to it. -/
theorem MemRel.single {cfg : Svm.MemCfg} {j : Sbpf.GuestMem} {s : Svm.Memory}
    (rodata : ∃ k, Window j.rodata (if cfg.lowerRodata then 0 else 0x100000000) k s.rodata)
    (stack : Window j.stack Svm.stackRegionStart 0 s.stack) (stackWritable : j.stack.writable = true)
    (stackSmall : s.stack.size ≤ 2 ^ 31) (heap : Window j.heap 0x300000000 0 s.heap)
    (heapWritable : j.heap.writable = true) (flat : j.extRegions = #[]) {r : Svm.InputRegion}
    (hin : s.input = #[r]) (hv0 : r.vaddrOffset = 0) (hdata : r.data = j.input.data)
    (hwr : r.writable = j.input.writable) (hres : j.input.data.size ≤ r.addressSpaceReserved)
    (hvaddr : j.input.vaddr = Svm.inputRegionStart) (hsmall : j.input.data.size ≤ 2 ^ 32) :
    MemRel cfg j s := by
  refine ⟨rodata, stack, stackWritable, stackSmall, heap, heapWritable, by simp [hin, flat],
    fun i hi => ?_, fun i k hik hk => ?_, hvaddr⟩
  · have hi0 : i = 0 := by simp [hin] at hi; omega
    subst hi0
    rw [show s.input[0]'hi = r by simp [hin]]
    refine ⟨?_, hdata.symm, hwr.symm, by rw [hdata]; exact hres, by rw [hv0, hdata]; omega⟩
    show j.input.vaddr = _
    rw [hvaddr, hv0]; rfl
  · simp [hin] at hk; omega

/-- trjitt keeps the pc to return to, `Svm` the pc of the call. -/
def FrameRel (f : Sbpf.CallFrame) (g : Svm.Frame) : Prop :=
  g.r6 = f.savedR6 ∧ g.r7 = f.savedR7 ∧ g.r8 = f.savedR8 ∧ g.r9 = f.savedR9 ∧
    g.r10 = f.savedR10 ∧ g.pc + 1 = f.returnPc

def FramesRel : List Sbpf.CallFrame → List Svm.Frame → Prop
  | [], [] => True
  | f :: fs, g :: gs => FrameRel f g ∧ FramesRel fs gs
  | _, _ => False

/-- The machine states agree. trjitt's fault and return-data fields, and
    `Svm`'s registers 11 to 15, are not related. -/
structure StateRel (p : Svm.Program) (j : Sbpf.VmState) (s : Svm.VmState) : Prop where
  regs : j.regs.size = 11
  reg : ∀ r : Svm.Reg, r.val < 11 → j.regs[r.val]! = s.getReg r
  pc : j.pc = s.pc
  cuSmall : s.cu < 2 ^ 63
  cu : j.cu = Int64.ofInt s.cu
  /-- trjitt pushes at the back, `Svm` at the head. -/
  frames : FramesRel j.frames.toList.reverse s.frames
  mem : MemRel p.memCfg j.mem s.mem

/-! ## Steps -/

/-- trjitt's instruction at the pc of `j` is a syscall with key `key`. -/
def AtSyscall (prog : Sbpf.VerifiedProgram) (j : Sbpf.VmState) (key : UInt32) : Prop :=
  prog.insns[j.pc]? = some (some (.callSyscall key))

/-- **One step.** Away from a syscall instruction, a trjitt step that
    continues is the `Svm` step, a trjitt exit is an `Svm` exit, and the
    faults that do not depend on memory are the `Svm` faults; related states
    stay related, and the account-growth total `Svm.Memory.resizeDelta` is
    kept (trjitt completes no store past a region's end, so the runtime
    grows no region). Nothing is claimed of an access violation or of a
    rejected call target. -/
def StepRefines : Prop :=
  ∀ (prog : Sbpf.VerifiedProgram) (p : Svm.Program) (sys : Sbpf.SyscallHandler)
    (j : Sbpf.VmState) (s : Svm.VmState),
    ProgRel prog p → StateRel p j s → (∀ key, ¬ AtSyscall prog j key) →
    match Sbpf.stepInsn prog sys j with
    | .cont j' => ∃ s', Svm.step p s = .next s' ∧ StateRel p j' s' ∧
        s'.mem.resizeDelta = s.mem.resizeDelta
    | .halt .ok j' => ∃ s', Svm.step p s = .exit s' ∧ StateRel p j' s' ∧
        s'.mem.resizeDelta = s.mem.resizeDelta
    | .halt .outOfCompute _ => Svm.step p s = .fault .exceededMaxInstructions s
    | .halt .executionOverrun j' => ∃ s', Svm.step p s = .fault .executionOverrun s' ∧
        StateRel p j' s'
    | .halt .divByZeroOrOverflow j' => ∃ s' f, Svm.step p s = .fault f s' ∧
        (f = .divideByZero ∨ f = .divideOverflow) ∧ StateRel p j' s'
    | .halt .callDepthExceeded j' => ∃ s', Svm.step p s = .fault .callDepthExceeded s' ∧
        StateRel p j' s'
    | .halt _ _ => True

/-- **A syscall instruction.** With compute units left, `Svm.step` reports
    the syscall with the state trjitt hands its handler: one unit charged
    and the pc past the call. -/
def SyscallRefines : Prop :=
  ∀ (prog : Sbpf.VerifiedProgram) (p : Svm.Program) (j : Sbpf.VmState) (s : Svm.VmState)
    (key : UInt32),
    ProgRel prog p → StateRel p j s → AtSyscall prog j key → 0 < s.cu →
    ∃ s', Svm.step p s = .syscall key s' ∧
      StateRel p { j with cu := j.cu - 1, pc := j.pc + 1 } s' ∧
      s'.mem.resizeDelta = s.mem.resizeDelta

/-! ## Runs -/

/-- The two syscall handlers agree whenever trjitt's continues: on related
    states, and an `Svm` environment satisfying `I`, the `Svm` handler
    completes, keeps `I`, and leaves a state related to trjitt's once `Svm`
    has clamped the meter to what the caller had, with the account-growth
    total as it was.

    A syscall never ends the program successfully (Agave and `Svm` have no
    such syscall: an exit is the `exit` instruction), so trjitt's handler
    halting with `.ok` is excluded.

    Discharged per syscall. A handler that never continues and halts with an
    error (`Trjitt.Sbpf.defaultSyscallHandler`) meets it against every `Svm`
    handler, which is the case of a run without syscalls. -/
def HandlerRel {σ : Type} (p : Svm.Program) (I : σ → Prop) (sysJ : Sbpf.SyscallHandler)
    (h : Svm.SyscallHandler σ) : Prop :=
  ∀ (key : UInt32) (j : Sbpf.VmState) (s : Svm.VmState) (env : σ), StateRel p j s → I env →
    match sysJ key j with
    | .cont j' => ∃ s' env', h key s env = .exit s' env' ∧ I env' ∧
        StateRel p j' { s' with cu := min s'.cu s.cu } ∧ s'.mem.resizeDelta = s.mem.resizeDelta
    | .halt .ok _ => False
    | .halt _ _ => True

/-- **Runs.** Every trjitt run that halts with `.ok` is a completed `Svm.run`
    from any related state, ending in a related state, for related handlers. -/
def RunRefines : Prop :=
  ∀ {σ : Type} (prog : Sbpf.VerifiedProgram) (p : Svm.Program) (I : σ → Prop)
    (sysJ : Sbpf.SyscallHandler) (h : Svm.SyscallHandler σ) (fuel : Nat)
    (j out : Sbpf.VmState) (s : Svm.VmState) (env : σ),
    ProgRel prog p → HandlerRel p I sysJ h → StateRel p j s → I env →
    Sbpf.runFuel prog sysJ fuel j = .halt .ok out →
    ∃ s' env', Svm.run p h s env = .exit s' env' ∧ I env' ∧ StateRel p out s' ∧
      s'.mem.resizeDelta = s.mem.resizeDelta

/-- **Runs without syscalls.** A trjitt run that halts with `.ok` under the
    handler that stops at any syscall is a completed `Svm.run` under every
    `Svm` handler, with the environment untouched. -/
def RunRefinesWithoutSyscalls : Prop :=
  ∀ {σ : Type} (prog : Sbpf.VerifiedProgram) (p : Svm.Program) (h : Svm.SyscallHandler σ)
    (fuel : Nat) (j out : Sbpf.VmState) (s : Svm.VmState) (env : σ),
    ProgRel prog p → StateRel p j s →
    Sbpf.runFuel prog Sbpf.defaultSyscallHandler fuel j = .halt .ok out →
    ∃ s', Svm.run p h s env = .exit s' env ∧ StateRel p out s' ∧
      s'.mem.resizeDelta = s.mem.resizeDelta

/-- The second statement is the first at the handler that never continues. -/
theorem withoutSyscalls_of_runRefines (run : RunRefines) : RunRefinesWithoutSyscalls := by
  intro σ prog p h fuel j out s env pr sr halted
  obtain ⟨s', env', ran, same, rel, resize⟩ :=
    run (σ := σ) prog p (· = env) Sbpf.defaultSyscallHandler h fuel j out s env pr
      (fun _ _ _ _ _ _ => trivial) sr rfl halted
  exact ⟨s', same ▸ ran, rel, resize⟩

end SolanaLift.Refine
