import RvLift.Run.Mem

/-!
# The compiled runner and its simulation theorem

`IState` is a concrete machine: `UInt64` registers in a `Vector`, paged memory, the input
as a list and the output as an array. `IState.abs` is the specification state it
represents. `execI`, `stepI` and `runFromI` compute `exec` (the table entry `sem i` run by
`Sem.run`), `step` and `runFrom` of `RvLift.Isa.Exec` one instruction class at a time, with
the `UInt64` operations of `RvLift.Run.Word` (`abs_execI` unfolds the table);
the decoder is the specification's `decode` itself, run once per word of the
executable segments ahead of the run (`DCache`: each entry carries `decode w = some i`,
and is used only when the word fetched at the pc is `w`).

`runI_eq` is the simulation theorem: for every concrete state `s` and fuel,
`runI fuel s` reports the instruction count `run fuel s.abs` reports and a final state
whose `abs` is `run`'s final state. The runner `rv-run` prints only values read
through `abs` (count, status, output), so what it prints is what `run` computes.
-/

namespace RvLift.Run
open RvLift.Isa

structure IState where
  pc : UInt64
  regs : Vector UInt64 32
  mem : PMem
  input : List UInt8
  output : Array UInt8
  status : Status

namespace IState

def abs (s : IState) : State where
  pc := s.pc.toBitVec
  x := fun i => s.regs[i.1].toBitVec
  mem := s.mem.abs
  input := s.input.map UInt8.toBitVec
  output := s.output.toList.map UInt8.toBitVec
  status := s.status

@[inline] def reg (s : IState) (r : Reg) : UInt64 := if r = 0 then 0 else s.regs[r.1]

@[inline] def setReg (s : IState) (r : Reg) (v : UInt64) : IState :=
  if r = 0 then s else { s with regs := s.regs.set r.1 v }

@[inline] def setPc (s : IState) (pc : UInt64) : IState := { s with pc := pc }
@[inline] def nextPc (s : IState) (len : UInt64 := 4) : IState := { s with pc := s.pc + len }
@[inline] def stop (s : IState) (f : Fault) : IState := { s with status := .fault f }

theorem toBitVec_reg (s : IState) (r : Reg) : (s.reg r).toBitVec = s.abs.reg r := by
  simp only [reg, State.reg, abs]; split <;> rfl

theorem abs_setReg (s : IState) (r : Reg) (v : UInt64) :
    (s.setReg r v).abs = s.abs.setReg r v.toBitVec := by
  simp only [setReg, State.setReg]
  split
  · rfl
  · simp only [abs, State.mk.injEq, and_true, true_and]
    funext i
    rw [Vector.getElem_set]
    by_cases h : i = r
    · subst h; simp
    · have : r.1 ≠ i.1 := fun e => h (Fin.ext e).symm
      simp [h, this]

theorem abs_setPc (s : IState) (pc : UInt64) : (s.setPc pc).abs = s.abs.setPc pc.toBitVec := rfl
theorem abs_nextPc (s : IState) (len : UInt64) : (s.nextPc len).abs = s.abs.nextPc len.toBitVec := rfl
theorem abs_stop (s : IState) (f : Fault) : (s.stop f).abs = s.abs.stop f := rfl
theorem abs_pc (s : IState) : s.pc.toBitVec = s.abs.pc := rfl
theorem abs_status (s : IState) : s.abs.status = s.status := rfl

end IState

@[inline] def alignedU (a : UInt64) : Bool := a &&& 1 == 0

theorem alignedU_eq (a : UInt64) : alignedU a = aligned2 a.toBitVec := by
  rw [alignedU, aligned2, Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← UInt64.toNat_inj,
    ← BitVec.toNat_inj]
  have e1 : (1 : UInt64).toNat = 2 ^ 1 - 1 := rfl
  simp only [UInt64.toNat_and, e1, Nat.and_two_pow_sub_one_eq_mod, UInt64.toNat_zero,
    BitVec.extractLsb'_toNat, Nat.shiftRight_zero, UInt64.toNat_toBitVec]
  rfl

def loadI : LOp → PMem → UInt64 → UInt64
  | .lb, m, a => sext8 (m.read8 a)
  | .lh, m, a => sext16 (m.read16F a)
  | .lw, m, a => sext32U (m.read32F a)
  | .ld, m, a => m.read64F a
  | .lbu, m, a => m.read8 a
  | .lhu, m, a => m.read16F a
  | .lwu, m, a => m.read32F a

theorem toBitVec_loadI (op : LOp) (m : PMem) (a : UInt64) :
    (loadI op m a).toBitVec = op.load m.abs a.toBitVec := by
  cases op <;> simp only [loadI, LOp.load, toBitVec_sext8, toBitVec_sext16, toBitVec_sext32U,
    PMem.read16F_eq, PMem.read32F_eq, PMem.read64F_eq, PMem.read8_eq, PMem.read16_eq, PMem.read32_eq, PMem.read64_eq]
  all_goals simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 8 ≤ 64),
    BitVec.setWidth_setWidth_of_le _ (by decide : 16 ≤ 64),
    BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]

def storeI : SWidth → PMem → UInt64 → UInt64 → PMem
  | .sb, m, a, v => m.write8 a v
  | .sh, m, a, v => m.write16 a v
  | .sw, m, a, v => m.write32 a v
  | .sd, m, a, v => m.write64 a v

theorem abs_storeI (op : SWidth) (m : PMem) (a v : UInt64) :
    (storeI op m a v).abs = op.store m.abs a.toBitVec v.toBitVec := by
  cases op <;> simp [storeI, SWidth.store, PMem.abs_write8, PMem.abs_write16, PMem.abs_write32,
    PMem.abs_write64]

open IState

/-- The ECALL interface of `RvLift.Isa.ecallExec`. The call number and file descriptor
are compared as the specification compares them; an ECALL is rare enough. -/
def ecallI (s : IState) : IState :=
  let a7 := (s.reg ABI.regA7).toBitVec
  let a0 := (s.reg ABI.regA0).toBitVec
  let a1 := s.reg ABI.regA1
  let a2 := s.reg ABI.regA2
  if a7 = ABI.callExit then { s with status := .halted a0 }
  else if a7 = ABI.callWrite then
    if a0 = 1 then
      { s with output := s.mem.readInto a1 a2.toBitVec.toNat s.output }.nextPc
    else s.stop (.ecall s.pc.toBitVec a7 a0)
  else if a7 = ABI.callRead then
    if a0 = 0 then
      let bytes := s.input.take a2.toBitVec.toNat
      ({ s with mem := s.mem.writeList a1 bytes, input := s.input.drop a2.toBitVec.toNat }.setReg
        ABI.regA0 (UInt64.ofNat bytes.length)).nextPc
    else s.stop (.ecall s.pc.toBitVec a7 a0)
  else if a7 = ABI.callMarker then s.nextPc
  else s.stop (.ecall s.pc.toBitVec a7 a0)

theorem abs_ecallI (s : IState) : (ecallI s).abs = ecallExec s.abs := by
  unfold ecallI ecallExec
  simp only [toBitVec_reg]
  by_cases h1 : s.abs.reg ABI.regA7 = ABI.callExit
  · simp only [h1, ite_true]; rfl
  simp only [h1, ite_false]
  by_cases h2 : s.abs.reg ABI.regA7 = ABI.callWrite
  · simp only [h2, ite_true]
    by_cases h3 : s.abs.reg ABI.regA0 = 1
    · simp only [h3, ite_true]
      rw [abs_nextPc]
      congr 1
      simp only [abs, PMem.readInto_eq, toBitVec_reg]
    · simp only [h3, ite_false]; rfl
  simp only [h2, ite_false]
  by_cases h4 : s.abs.reg ABI.regA7 = ABI.callRead
  · simp only [h4, ite_true]
    by_cases h5 : s.abs.reg ABI.regA0 = 0
    · simp only [h5, ite_true]
      rw [abs_nextPc, abs_setReg]
      congr 2
      · simp only [abs, PMem.abs_writeList, List.map_take, List.map_drop, toBitVec_reg]
      · simp [abs, UInt64.toBitVec_ofNat']
    · simp only [h5, ite_false]; rfl
  simp only [h4, ite_false]
  by_cases h6 : s.abs.reg ABI.regA7 = ABI.callMarker
  · simp only [h6, ite_true]; rfl
  · simp only [h6, ite_false]; rfl

/-- One instruction of `len` bytes, on the concrete machine. -/
def execI (len : UInt64) (i : Instr) (s : IState) : IState :=
  match i with
  | .rtype op rd rs1 rs2 => (s.setReg rd (op.evalU (s.reg rs1) (s.reg rs2))).nextPc len
  | .itype op rd rs1 imm => (s.setReg rd (op.evalU (s.reg rs1) (immI64 imm))).nextPc len
  | .shiftiop op rd rs1 sh => (s.setReg rd (op.evalU (s.reg rs1) (ofField sh))).nextPc len
  | .rtypew op rd rs1 rs2 => (s.setReg rd (op.evalU (s.reg rs1) (s.reg rs2))).nextPc len
  | .shiftiwop op rd rs1 sh => (s.setReg rd (op.evalWU (s.reg rs1) (ofField sh))).nextPc len
  | .addiw rd rs1 imm => (s.setReg rd (addiwU (s.reg rs1) (immI64 imm))).nextPc len
  | .utype .lui rd imm => (s.setReg rd (immU64 imm)).nextPc len
  | .utype .auipc rd imm => (s.setReg rd (s.pc + immU64 imm)).nextPc len
  | .jal rd imm =>
    let t := s.pc + immJ64 imm
    if alignedU t then (s.setReg rd (s.pc + len)).setPc t
    else s.stop (.jumpMisaligned s.pc.toBitVec t.toBitVec)
  | .jalr rd rs1 imm =>
    let t := (s.reg rs1 + immI64 imm) &&& ~~~1
    if alignedU t then (s.setReg rd (s.pc + len)).setPc t
    else s.stop (.jumpMisaligned s.pc.toBitVec t.toBitVec)
  | .branch op rs1 rs2 imm =>
    if op.condU (s.reg rs1) (s.reg rs2) then
      let t := s.pc + immB64 imm
      if alignedU t then s.setPc t else s.stop (.jumpMisaligned s.pc.toBitVec t.toBitVec)
    else s.nextPc len
  | .load op rd rs1 imm => (s.setReg rd (loadI op s.mem (s.reg rs1 + immI64 imm))).nextPc len
  | .store op rs1 rs2 imm =>
    { s with mem := storeI op s.mem (s.reg rs1 + immI64 imm) (s.reg rs2) }.nextPc len
  | .mul op rd rs1 rs2 => (s.setReg rd (op.evalU (s.reg rs1) (s.reg rs2))).nextPc len
  | .mulw op rd rs1 rs2 => (s.setReg rd (op.evalU (s.reg rs1) (s.reg rs2))).nextPc len
  | .fence => s.nextPc len
  | .ecall => ecallI s
  | .ebreak => s.stop (.ebreak s.pc.toBitVec)

theorem abs_execI (len : UInt64) (i : Instr) (s : IState) :
    (execI len i s).abs = execLen len.toBitVec i s.abs := by
  rw [execLen]
  cases i <;> simp only [semAt, Sem.run, Sem.apply, Sem.jumpTo, Term.eval, Term.eval_pcPlus,
    Term.eval_addr, Op1.eval, Op2.eval]
  case rtype op rd rs1 rs2 =>
    simp only [execI, abs_nextPc, abs_setReg, toBitVec_ROp_evalU, toBitVec_reg]
  case itype op rd rs1 imm =>
    simp only [execI, abs_nextPc, abs_setReg, toBitVec_IOp_evalU, toBitVec_reg]
  case shiftiop op rd rs1 sh =>
    simp only [execI, abs_nextPc, abs_setReg, toBitVec_SOp_evalU, toBitVec_reg]
  case rtypew op rd rs1 rs2 =>
    simp only [execI, abs_nextPc, abs_setReg, toBitVec_RWOp_evalU, toBitVec_reg]
  case shiftiwop op rd rs1 sh =>
    simp only [execI, abs_nextPc, abs_setReg, toBitVec_SOp_evalWU, toBitVec_reg]
  case addiw rd rs1 imm =>
    simp only [execI, abs_nextPc, abs_setReg, toBitVec_addiwU, toBitVec_reg]
  case utype op rd imm =>
    cases op <;> simp only [execI, Term.eval, Term.eval_pcPlus, abs_nextPc, abs_setReg,
      toBitVec_immU64, UInt64.toBitVec_add, abs_pc]
  case jal rd imm =>
    simp only [execI, alignedU_eq, UInt64.toBitVec_add, toBitVec_immJ64, abs_pc,
      apply_ite IState.abs]
    refine ite_congr rfl (fun _ => ?_) (fun _ => rfl)
    rw [abs_setPc, abs_setReg]; simp only [UInt64.toBitVec_add, toBitVec_immJ64, abs_pc]
  case jalr rd rs1 imm =>
    have t1 : UInt64.toBitVec 1 = 1 := rfl
    simp only [execI, ROp.eval, alignedU_eq, UInt64.toBitVec_add, UInt64.toBitVec_and,
      UInt64.toBitVec_not, toBitVec_immI64, toBitVec_reg, t1, apply_ite IState.abs]
    refine ite_congr rfl (fun _ => ?_) (fun _ => rfl)
    rw [abs_setPc, abs_setReg]
    simp only [UInt64.toBitVec_add, UInt64.toBitVec_and, UInt64.toBitVec_not, toBitVec_immI64,
      toBitVec_reg, abs_pc, t1]
  case branch op rs1 rs2 imm =>
    simp only [execI, BOp.condU_eq, toBitVec_reg, apply_ite IState.abs]
    refine ite_congr rfl (fun _ => ?_) (fun _ => rfl)
    simp only [alignedU_eq, UInt64.toBitVec_add, toBitVec_immB64, abs_pc]
    refine ite_congr rfl (fun _ => ?_) (fun _ => rfl)
    rw [abs_setPc, UInt64.toBitVec_add, toBitVec_immB64]; rfl
  case load op rd rs1 imm =>
    simp only [execI, abs_nextPc, abs_setReg, toBitVec_loadI, UInt64.toBitVec_add,
      toBitVec_immI64, toBitVec_reg]
    rfl
  case store op rs1 rs2 imm =>
    simp only [execI, abs_nextPc]
    simp only [abs, abs_storeI, UInt64.toBitVec_add, toBitVec_immI64, toBitVec_reg]
  case mul op rd rs1 rs2 =>
    simp only [execI, abs_nextPc, abs_setReg, toBitVec_MOp_evalU, toBitVec_reg]
  case mulw op rd rs1 rs2 =>
    simp only [execI, abs_nextPc, abs_setReg, toBitVec_MWOp_evalU, toBitVec_reg]
  case fence => rfl
  case ecall => exact abs_ecallI s
  case ebreak => rfl

/-- The instruction word at the pc. -/
@[inline] def fetchI (s : IState) : UInt32 := (s.mem.read32F s.pc).toUInt32

theorem toBitVec_fetchI (s : IState) : (fetchI s).toBitVec = fetch s.abs := by
  simp only [fetchI, fetch, UInt64.toBitVec_toUInt32, PMem.read32F_eq, PMem.read32_eq]
  show BitVec.setWidth 32 (BitVec.setWidth 64 (s.mem.abs.read32 s.pc.toBitVec)) =
    s.mem.abs.read32 s.pc.toBitVec
  rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]

/-- The instruction that starts at the 32 bits `w`, with its length as a machine word. -/
def decodeU (w : UInt32) : Option (Instr × UInt64) :=
  (decodeWord w.toBitVec).map fun p => (p.1, ⟨p.2⟩)

/-- A decoded instruction with the 32 bits it decodes from. -/
abbrev Decoded := {p : UInt32 × Instr × UInt64 // decodeU p.1 = some p.2}

def Decoded.mk? (w : UInt32) : Option Decoded :=
  match h : decodeU w with
  | some i => some ⟨(w, i), h⟩
  | none => none

/-- Instructions decoded ahead of the run, by `(pc - base) / 2`: an instruction may start at any
halfword. The runner still fetches the 32 bits at the pc from memory and uses an entry only when
its word is those bits, so the cache needs no relation to memory: each entry carries
`decodeU w = some p`. -/
structure DCache where
  base : UInt64
  arr : Array (Option Decoded)

def DCache.empty : DCache := ⟨0, #[]⟩

/-- Decode at the `n` halfwords from `base` of memory `m`. -/
def DCache.build (m : PMem) (base : UInt64) (n : Nat) : DCache :=
  ⟨base, (Array.range n).map fun k => Decoded.mk? (m.read32F (base + 2 * k.toUInt64)).toUInt32⟩

@[inline] def DCache.decodeAt (c : DCache) (pc : UInt64) (w : UInt32) : Option (Instr × UInt64) :=
  let k := ((pc - c.base) >>> 1).toNat
  if h : k < c.arr.size then
    match c.arr[k] with
    | some e => if e.1.1 = w then some e.1.2 else decodeU w
    | none => decodeU w
  else decodeU w

theorem DCache.decodeAt_eq (c : DCache) (pc : UInt64) (w : UInt32) :
    c.decodeAt pc w = decodeU w := by
  unfold decodeAt
  simp only []
  split
  · split
    · rename_i e _
      split
      · rename_i hw; rw [← hw, e.2]
      · rfl
    · rfl
  · rfl

def stepI (c : DCache) (s : IState) : IState :=
  match s.status with
  | .running =>
    if alignedU s.pc then
      match c.decodeAt s.pc (fetchI s) with
      | some (i, len) => execI len i s
      | none => s.stop (.illegal s.pc.toBitVec (fetchI s).toBitVec)
    else s.stop (.fetchMisaligned s.pc.toBitVec)
  | _ => s

theorem abs_stepI (c : DCache) (s : IState) : (stepI c s).abs = step s.abs := by
  unfold stepI step
  rw [abs_status, DCache.decodeAt_eq]
  cases h : s.status with
  | running =>
    simp only [alignedU_eq, abs_pc, toBitVec_fetchI]
    by_cases ha : aligned2 s.abs.pc
    · simp only [ha, ite_true]
      simp only [decodeU, Isa.decodeAt_eq, toBitVec_fetchI]
      cases hd : decodeWord (fetch s.abs) with
      | some p => exact abs_execI ⟨p.2⟩ p.1 s
      | none => rfl
    · simp only [ha, Bool.false_eq_true, ite_false]; rfl
  | halted c => rfl
  | fault f => rfl

def runFromI (c : DCache) : Nat → Nat → IState → Nat × IState
  | 0, k, s => (k, s)
  | n + 1, k, s =>
    match s.status with
    | .running => runFromI c n (k + 1) (stepI c s)
    | _ => (k, s)

def runI (c : DCache) (fuel : Nat) (s : IState) : Nat × IState := runFromI c fuel 0 s

theorem runFromI_eq (c : DCache) (n k : Nat) (s : IState) :
    ((runFromI c n k s).1, (runFromI c n k s).2.abs) = runFrom n k s.abs := by
  induction n generalizing k s with
  | zero => rfl
  | succ n ih =>
    simp only [runFromI, runFrom, abs_status]
    cases h : s.status with
    | running => simp only; rw [ih, abs_stepI]
    | halted c => rfl
    | fault f => rfl

/-- The simulation theorem: the runner computes the specification's `run`. -/
theorem runI_eq (c : DCache) (fuel : Nat) (s : IState) :
    ((runI c fuel s).1, (runI c fuel s).2.abs) = run fuel s.abs :=
  runFromI_eq c fuel 0 s

end RvLift.Run
