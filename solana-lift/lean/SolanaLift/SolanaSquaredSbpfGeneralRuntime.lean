-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SolanaSquaredSbpfGeneral
import SolanaLift.SolanaSquaredSbpfEvidence

/-!
# Serialization and readback for general sparse sBPF calls

The entry relation compares actual ABI bytes with the before column. The exit
buffer is computed by replacing just the bytes covered by the after column.
The account, owner and privilege checks run on this reconstructed buffer.
-/

namespace SolanaLift.SolanaSquared.SbpfGeneral

open Svm Trjitt SolanaLift.Refine SolanaLift.SbpfZkExec SolanaLift.Cpi
open PanZk.Zkvm
open PanZk.Zkvm.SbpfChipletSound (Stmt HasWord wordLen)
open SolanaLift.SolanaSquared.SbpfEvidence (LegacyEnv zeroByteArray_get! pubkeyOfDg)

set_option autoImplicit false

variable {env : ExecEnv} {t : TxnCtx} {instr : InstrInfo} {sr : Serialized}
  {d : DeployedSparse env} {c : Call}

def initial (buf : ByteArray) : SbpfWordSem.Bytes := fun a =>
  if a.toNat < SbpfWordSem.inputBase.toNat then 0#8
  else (buf.get! (a.toNat - SbpfWordSem.inputBase.toNat)).toBitVec

/-- The guest stack and heap start empty even with stack-frame gaps. -/
theorem guest_initial (buf : ByteArray) (r2 : UInt64) :
    guestBytes d.v0 (MainnetBench.scenarioVm d.rc.image d.rc.prog buf (Int64.ofInt 200000) r2).mem =
      initial buf := by
  funext a
  unfold guestBytes initial MainnetBench.scenarioVm
  by_cases heap : a.toNat < SbpfWordSem.heapBase.toNat
  · have input : a.toNat < SbpfWordSem.inputBase.toNat :=
      Nat.lt_trans heap (by decide)
    simp only [heap, input, ↓reduceIte, zeroByteArray_get!]
    rfl
  · simp only [heap, ↓reduceIte, zeroByteArray_get!]
    split <;> rfl

def DeployedSparse.buffer (d : DeployedSparse env) (t : TxnCtx) (instr : InstrInfo) : ByteArray :=
  Bytes.u64le instr.accounts.size ++ legacyRecords t instr instr.accounts.size ++
    Bytes.u64le instr.data.size ++ instr.data ++ (pubkeyOfDg d.key).bytes

/-- Conditions on the actual transaction, budget, and entry column only.
The program id occurs both in the transaction table and at the end of the ABI. -/
structure Entry (d : DeployedSparse env) (c : Call) (t : TxnCtx) (instr : InstrInfo) : Prop where
  legacy : LegacyEnv env
  height : t.stackHeight = 1
  key : t.programKey? instr = some (pubkeyOfDg d.key)
  count : instr.accounts.size ≤ maxInstrAccounts
  resolves : Resolves t instr
  units : c.cu.toNat ≤ 200000
  size : (d.buffer t instr).size = c.inputLen.toNat
  small : c.inputLen.toNat < 2 ^ 32
  before : ∀ w ∈ c.dict, HasWord c.inputLen (initial (d.buffer t instr)) w.addr w.before

structure SerializedEntry (d : DeployedSparse env) (t : TxnCtx) (instr : InstrInfo) (sr : Serialized) : Prop where
  ok : serializeParameters (SerializeCfg.ofFeatures env.features) t instr false = .ok sr
  input : sr.inputRegions t instr = #[wholeInput sr.buffer]
  regions : sr.regions = #[wholeRegion sr.buffer.size]
  bytes : sr.buffer = d.buffer t instr
  count : sr.preLens.size = instr.accounts.size
  preLens : ∀ j, j < instr.accounts.size → sr.preLens.getD j 0 = legacyPreLen t instr j

theorem Entry.serialized (e : Entry d c t instr) : ∃ sr, SerializedEntry d t instr sr := by
  obtain ⟨r, ok, inp, reg, bytes, _, count, lens⟩ :=
    serialize_legacy (SerializeCfg.ofFeatures env.features) e.legacy.noVas t instr _
      e.count e.key e.resolves
  refine ⟨r, ok, inp, reg, ?_, count, lens⟩
  rw [bytes]
  have noPtr : (SerializeCfg.ofFeatures env.features).directAccountPointers = false :=
    e.legacy.noDirectPtr
  simp [legacyTail, noPtr, DeployedSparse.buffer]

set_option maxHeartbeats 1500000 in
/-- Common entry facts. The empty invocation list here concerns the CPI bridge.
The recorded rent tape is handled separately by syscall replay. -/
theorem Entry.states (e : Entry d c t instr) (ser : SerializedEntry d t instr sr) :
    StatesRun env 0 d.rc t instr 200000 sr (d.statement {c with tape := []}) 200000#64 []
      (entryCtx env t instr sr) := by
  let st := d.statement {c with tape := []}
  let sys := SvmSyscalls.SyscallCfg.ofProgram d.rc.prog
  let j := Refine.fullRoVm d.rc sr.buffer (Int64.ofInt 200000) 0
  have roLe : d.rc.loaded.rodataSz ≤ d.rc.loaded.image.size := by
    have h := d.rc.rodata
    simp only [Refine.rodataB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.2
  have roAddr : j.mem.rodata.vaddr.toBitVec = st.roVaddr := by
    show (UInt64.ofNat (Refine.roBase d.rc.image)).toBitVec = _
    unfold Refine.roBase
    rw [d.version]
    dsimp only [st, DeployedSparse.statement]
    cases d.v0 <;> decide
  have heap := e.legacy.heap
  have hb : sr.buffer.size = c.inputLen.toNat := ser.bytes ▸ e.size
  refine {
    serialized := ser.ok
    input := ser.input
    regions := ser.regions
    small := hb.symm ▸ e.small
    noVas := e.legacy.noVas
    cu_lt := by decide
    heap := by rw [heap]; exact Nat.le_refl _
    heapMax := by rw [heap]; decide
    units := by rw [heap]; decide
    covers := e.units
    between := d.between c e.small
    cfgRel := d.cfgRel c
    prog := d.progOk c e.small
    height := by rw [e.height]; rfl
    entry := ⟨sysCfgOf sys, sys, j, entryMemory d.rc.loaded env.heapSize sr.buffer t.resizeDelta,
      sysCfgOf_rel (fun _ => rfl), rfl, rfl, e.height.symm, rfl,
      Or.inr (by simp [j, e.legacy.noR2]),
      { stack_vaddr := rfl
        stack_size := by
          show (Sbpf.zeroByteArray d.stackSize).size = (BitVec.ofNat 64 d.stackSize).toNat
          rw [Sbpf.zeroByteArray_size, BitVec.toNat_ofNat, Nat.mod_eq_of_lt
            (by have := d.stack_bounds; omega)]
        stack_writable := rfl
        heap_vaddr := rfl
        heap_size := by
          simp [j, Refine.fullRoVm, MainnetBench.scenarioVm, DeployedSparse.statement, Stmt.cfg]
        heap_writable := rfl
        input_vaddr := rfl
        input_size := by show sr.buffer.data.size = _; rw [ByteArray.size_data, hb]; rfl
        input_writable := rfl
        ro_vaddr := roAddr
        ro_size := by
          show (d.rc.loaded.image.extract 0 d.rc.loaded.rodataSz).size = (BitVec.ofNat 64 d.ro.length).toNat
          rw [ByteArray.size_extract, Nat.min_eq_left roLe, Nat.sub_zero, d.ro_size,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := d.ro_lt; omega)]
        ext := rfl },
      by show d.rc.prog.entryPc < 2 ^ 64; rw [d.entry_eq]; exact d.entry.isLt,
      by intro k hk
         unfold guestRo
         rw [roAddr, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
           Nat.mod_eq_of_lt (by change k < d.ro.length at hk; have := d.ro_lt; omega)]
         exact d.ro_bytes k hk,
      { r0 := rfl
        regs := fun i hi1 hi2 => by
          dsimp only [initSt, DeployedSparse.statement, entryRegs]
          simp only [j, Refine.fullRoVm, MainnetBench.scenarioVm, d.rc.version,
            Bool.false_eq_true, ↓reduceIte]
          rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> first | decide | omega
        pc := by
          unfold initSt
          simp only [j, Refine.fullRoVm, MainnetBench.scenarioVm, d.entry_eq, BitVec.ofNat_toNat]
          rfl
        cu := rfl
        frames := rfl
        mem := rfl },
      by
        change ∀ w ∈ c.dict, HasWord c.inputLen (guestBytes d.v0
          (MainnetBench.scenarioVm d.rc.image d.rc.prog sr.buffer (Int64.ofInt 200000) 0).mem)
          w.addr w.before
        rw [guest_initial, ser.bytes]
        exact e.before,
      Shape.refl _, rfl⟩
    records := rfl
    invokes := fun _ h => nomatch h
    callees := fun _ h => nomatch h }

/-- Only the active part of the last word is read. A byte outside the touched
dictionary keeps its original value, including an untouched account's data. -/
def Call.output (c : Call) (buf : ByteArray) : ByteArray :=
  ofByteList ((List.range c.inputLen.toNat).map fun i =>
    let a := SbpfWordSem.inputBase + BitVec.ofNat 64 i
    match c.dict.find? (fun w => w.addr == SbpfWordSem.alignW a) with
    | none => (buf.get! i).toBitVec
    | some w => (w.after >>> (8 * (i % 8))).setWidth 8)

theorem readback (e : Entry d c t instr) (ser : SerializedEntry d t instr sr)
    {s : SbpfWordSem.St}
    (ends : Ends (d.statement c) (entryBytes env d.rc sr (d.statement c) 200000#64) s) :
    inputOf ((d.statement c).cfg 200000#64) s = c.output (d.buffer t instr) := by
  unfold inputOf SbpfWordSem.readBytes Call.output
  congr 1
  apply List.map_congr_left
  intro i hi
  change i ∈ List.range c.inputLen.toNat at hi
  have lt := List.mem_range.1 hi
  let a := SbpfWordSem.inputBase + BitVec.ofNat 64 i
  have small := e.small
  have base : a.toNat = 0x400000000 + i := by
    unfold a
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    show (0x400000000 + _) % _ = _
    omega
  dsimp only
  split
  · rename_i hf
    rw [ends.rest a (fun w hw eq => by
      have h := List.find?_eq_none.mp hf w hw
      simp [a] at eq
      simp [eq] at h)]
    unfold entryBytes
    change guestBytes d.v0 (MainnetBench.scenarioVm d.rc.image d.rc.prog sr.buffer
      (Int64.ofInt 200000) _).mem a = _
    rw [guest_initial, ser.bytes]
    simp [initial, base, SbpfWordSem.inputBase] <;> omega
  · rename_i w hf
    have addr : w.addr = SbpfWordSem.alignW a := by simpa using List.find?_some hf
    have al := SbpfWordSem.alignW_toNat a
    have atByte : a = w.addr + BitVec.ofNat 64 (i % 8) := by
      apply BitVec.eq_of_toNat_eq
      rw [base, addr, BitVec.toNat_add, al, base, BitVec.toNat_ofNat]
      omega
    change s.mem a = _
    rw [atByte]
    apply ends.after w (List.mem_of_find?_eq_some hf)
    change i % 8 < wordLen c.inputLen w.addr
    unfold wordLen
    rw [addr, show SbpfWordSem.inputBase.toNat = 0x400000000 from rfl]
    split <;> omega

/-- Run the same account write checks as the bank, including owner checks,
on a buffer determined by entry bytes and the after column alone. -/
def outcome (d : DeployedSparse env) (c : Call) (t : TxnCtx) (instr : InstrInfo)
    (lens : Array Nat) : InstrOutcome :=
  let r := deserializeParameters (SerializeCfg.ofFeatures env.features) t instr false lens
    (c.output (d.buffer t instr))
  { txn := r.2, cu := 200000 - c.cu.toNat, result := .ofExcept r.1 }

theorem returned_eq (e : Entry d c t instr) (ser : SerializedEntry d t instr sr)
    {s : SbpfWordSem.St}
    (ends : Ends (d.statement c) (entryBytes env d.rc sr (d.statement c) 200000#64) s) :
    returned env.features sr.preLens instr ((d.statement c).cfg 200000#64) t s =
      outcome d c t instr sr.preLens := by
  unfold returned
  rw [ends.cu, ends.exitCode, readback e ser ends]
  rfl

def Executes (d : DeployedSparse env) (c : Call) (t : TxnCtx) (instr : InstrInfo) : Prop :=
  ∃ sr, SerializedEntry d t instr sr ∧
    bpfExecute (executeInstrN 1 env) env t instr 200000
        ⟨d.rc.loaded, d.rc.loaded.toProgram env.features⟩ false =
      outcome d c t instr sr.preLens

/-- The case without recorded host calls. There is no restriction on the
number, lengths, order or duplication of the accounts beyond serialization. -/
theorem Entry.executes (e : Entry d c t instr) (empty : c.tape = []) (pf : (d.statement c).Proves) :
    Executes d c t instr := by
  obtain ⟨sr, ser⟩ := e.serialized
  have st := e.states ser
  rw [show {c with tape := []} = c by rw [← empty]] at st
  obtain ⟨s, exe, ends⟩ := proved_invoking_refines st pf
  exact ⟨sr, ser, exe.trans (returned_eq e ser ends)⟩

#assert_std_axioms Entry.serialized Entry.states readback returned_eq Entry.executes

end SolanaLift.SolanaSquared.SbpfGeneral
