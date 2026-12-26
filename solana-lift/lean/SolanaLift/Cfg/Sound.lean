-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Cfg.ReceiverCheck
import SolanaLift.Path.Bridge

/-!
The general decoded-witness theorem is `sbpfCfg_receiver_refines_svm` below.
It validates arbitrary registered regions against the loaded instructions.
The shorter proof for the conditional return book derives the machine
transition directly from its arithmetic gates. -/

/-! Circuit refinement of the conditional return book. Its only lookup table
is the relocated code. No RAM, span or syscall ports exist in these two
regions. The two continuation inputs are unordered at the link boundary. -/
namespace SolanaLift.Cfg.Branch
open Trjitt Trjitt.Sbpf SolanaLift.Path SolanaLift.Refine
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets
set_option autoImplicit false

def root (x : UInt64) (budget : Nat) : List W :=
  [1,0,0,0,1,0,0,BitVec.ofNat 64 budget,0,0x400000000,x.toBitVec,0,0,0,0,0,0,0,0x200001000]

/-- Public entry plus active sends balances active receives. Terminal
output has no send. The three text lookups are keyed by slot. -/
structure Satisfied (a b c : W) (x : UInt64) (budget : Nat) (u v : Lane) : Prop where
  first : (diamond a b).Sat [] u
  last : (ret c).Sat [] v
  active : u 0 = 1 ∧ v 0 = 1
  links : List.Perm [root x budget, middle.map u] [input.map u, input.map v]
  code : u 5 = 0 ∧ u 26 = a ∧ u 27 = b ∧ v 5 = 2 ∧ v 26 = c

theorem link_values {a b c : W} {x : UInt64} {budget : Nat} {u v : Lane}
    (h : Satisfied a b c x budget u v) :
    u 7 = BitVec.ofNat 64 budget ∧ u 10 = x.toBitVec ∧ v 7 = u 20 ∧ v 8 = u 21 := by
  have hm : root x budget ∈ [input.map u, input.map v] :=
    h.links.mem_iff.mp (by simp)
  have he : root x budget = input.map u := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with e | e
    · exact e
    · have bad := congrArg (fun l : List W => l[5]?) e
      change some 0 = some (v 5) at bad
      rw [h.code.2.2.2.1] at bad
      contradiction
  have hp := h.links
  rw [he] at hp
  have e : middle.map u = input.map v := by simpa using List.perm_singleton.mp (List.Perm.cons_inv hp)
  exact ⟨(congrArg (fun l : List W => l[7]!) he).symm,
         (congrArg (fun l : List W => l[10]!) he).symm,
         (congrArg (fun l : List W => l[7]!) e).symm,
         (congrArg (fun l : List W => l[8]!) e).symm⟩

theorem outputs {a b c : W} {x : UInt64} {budget : Nat} {u v : Lane}
    (h : Satisfied a b c x budget u v) (hb : budget < 2^63) :
    v 8 = (if x = 0 then 1 else 0) ∧ (v 20).toNat + (2 + (v 8).toNat) = budget := by
  obtain ⟨bu,xx,mid,code⟩ := link_values h
  obtain ⟨hz,hcu⟩ := diamond_sound h.first h.active.1
  have he := ret_sound h.last h.active.2
  rw [mid] at he
  rw [bu, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hcu
  rw [code]
  rw [xx] at hz
  refine ⟨?_, by omega⟩
  rw [hz]
  split <;> split <;> first | rfl | (exfalso; apply ‹_ ≠ _›; exact UInt64.eq_of_toBitVec_eq ‹_›) |
    (subst x; contradiction)

def start (m : GuestMem) (x : UInt64) (budget : Nat) : VmState :=
  {regs := entryRegs x, pc := 0, cu := Int64.ofInt budget, frames := #[], mem := m}

private theorem positive (n : Nat) (h : n < 2^63) (hp : 0 < n) :
    ¬ Int64.ofInt n ≤ 0 := by
  rw [Int64.le_iff_toInt_le, Int64.toInt_zero, Int64.toInt_ofInt,
    Int.bmod_eq_of_le (by omega) (by simp [Int64.size]; omega)]
  omega

private theorem debit (n : Nat) : Int64.ofInt (↑n + 1) - 1 = Int64.ofInt n := by
  apply Int64.toInt_inj.mp
  rw [Int64.toInt_sub]
  simp [Int64.toInt_ofInt]

set_option maxHeartbeats 1500000 in
theorem machine (p : VerifiedProgram) (hi : p.insns = programText) (hs : p.numSlots = 3)
    (m : GuestMem) (x : UInt64) (left : Nat) (z : W)
    (hz : z = if x = 0 then 1 else 0) (hb : left + (2 + z.toNat) < 2^63) :
    let cost := 2 + z.toNat
    let s := start m x (left + cost)
    ∃ out, runFuel p defaultSyscallHandler cost s = .halt .ok out ∧
      out.getReg 0 = UInt64.ofBitVec z ∧ out.mem = m ∧
      out.cu = s.cu - OfNat.ofNat cost := by
  subst z
  have f0 : p.insns[0]! = some (.jcc64Imm .ne 2 1 0) := by rw [hi]; rfl
  have f1 : p.insns[1]! = some (.alu64Imm .mov 0 1) := by rw [hi]; rfl
  have f2 : p.insns[2]! = some .exit := by rw [hi]; rfl
  by_cases hx : x = 0
  · subst x
    change left + 3 < 2^63 at hb
    have h3 := positive (left+3) hb (by omega)
    have h2 := positive (left+2) (by omega) (by omega)
    have h1 := positive (left+1) (by omega) (by omega)
    let s := start m 0 (left+3)
    have eq1 : stepInsn p defaultSyscallHandler s = .cont {s with pc := 1, cu := s.cu-1} := by
      unfold stepInsn
      rw [ite_eq_right (show ¬s.cu ≤ 0 from h3), show s.pc = 0 from rfl, ite_eq_right (by omega), f0]
      rfl
    have eq2 : stepInsn p defaultSyscallHandler {s with pc := 1, cu := s.cu-1} =
        .cont {s.setReg 0 1 with pc := 2, cu := s.cu-1-1} := by
      have he : s.cu-1 = Int64.ofInt (↑(left+2 : Nat)) := debit (left+2)
      unfold stepInsn
      rw [ite_eq_right (by change ¬ s.cu-1 ≤ 0; rwa [he]),
        ite_eq_right (by change ¬ 1 ≥ p.numSlots; omega), f1]
      rfl
    have eq3 : stepInsn p defaultSyscallHandler {s.setReg 0 1 with pc := 2, cu := s.cu-1-1} =
        .halt .ok {s.setReg 0 1 with pc := 2, cu := s.cu-1-1-1} := by
      have he : s.cu-1-1 = Int64.ofInt (↑(left+1 : Nat)) := by
        rw [show s.cu-1 = _ from debit (left+2)]; exact debit (left+1)
      unfold stepInsn
      rw [ite_eq_right (by change ¬ s.cu-1-1 ≤ 0; rwa [he]),
        ite_eq_right (by change ¬ 2 ≥ p.numSlots; omega), f2]
      rfl
    refine ⟨{s.setReg 0 1 with pc := 2, cu := s.cu-1-1-1}, ?_, rfl, rfl, ?_⟩
    · change runFuel _ _ 3 s = _
      simp only [runFuel, eq1, eq2, eq3]
    · change s.cu-1-1-1 = s.cu-3
      rw [Int64.sub_sub, Int64.sub_sub]; rfl
  · rw [ite_eq_right hx] at hb ⊢
    change left + 2 < 2^63 at hb
    let s := start m x (left+2)
    have h2 := positive (left+2) hb (by omega)
    have h1 := positive (left+1) (by omega) (by omega)
    have eq1 : stepInsn p defaultSyscallHandler s = .cont {s with pc := 2, cu := s.cu-1} := by
      unfold stepInsn
      rw [ite_eq_right (show ¬s.cu ≤ 0 from h2), show s.pc = 0 from rfl, ite_eq_right (by omega), f0]
      change StepOutcome.cont {s with cu := s.cu-1, pc :=
        if (x != 0) then 2 else 1} = _
      simp [hx]
    have eq2 : stepInsn p defaultSyscallHandler {s with pc := 2, cu := s.cu-1} =
        .halt .ok {s with pc := 2, cu := s.cu-1-1} := by
      have he : s.cu-1 = Int64.ofInt (↑(left+1 : Nat)) := debit (left+1)
      unfold stepInsn
      rw [ite_eq_right (by change ¬ s.cu-1 ≤ 0; rwa [he]),
        ite_eq_right (by change ¬ 2 ≥ p.numSlots; omega), f2]
      rfl
    refine ⟨{s with pc := 2, cu := s.cu-1-1}, ?_, rfl, rfl, ?_⟩
    · change runFuel _ _ 2 s = _
      simp only [runFuel, eq1, eq2]
    · change s.cu-1-1 = s.cu-2
      rw [Int64.sub_sub]; rfl

theorem circuit_run {a b c : W} {x : UInt64} {budget : Nat} {u v : Lane}
    (h : Satisfied a b c x budget u v) (hb : budget < 2^63)
    (p : VerifiedProgram) (hi : p.insns = programText) (hs : p.numSlots = 3)
    (m : GuestMem) :
    ∃ out, runFuel p defaultSyscallHandler (2 + (v 8).toNat) (start m x budget) = .halt .ok out ∧
      out.getReg 0 = UInt64.ofBitVec (v 8) ∧ out.mem = m ∧
      out.cu = Int64.ofInt budget - OfNat.ofNat (2 + (v 8).toNat) := by
  obtain ⟨hz,eq⟩ := outputs h hb
  rw [← eq]
  exact machine p hi hs m x _ _ hz (eq.symm ▸ hb)

def slot (im : LoadedElf) (i : Nat) := (readU64LE im.text (8*i)).toBitVec

def arg (f : Svm.FeatureSet) (sr : Svm.Serialized) : UInt64 :=
  UInt64.ofNat (if f.active .provide_instruction_data_offset_in_vm_r2 then sr.instrDataAddr else 0)

def shape (env : Svm.ExecEnv) (t : Svm.TxnCtx) (i : Svm.InstrInfo) (sr : Svm.Serialized) : RunShape :=
  ⟨entryRegs (arg env.features sr), Svm.stackMax, env.heapSize, (sr.inputRegions t i).map regionShape⟩

/- Direct circuit theorem for the conditional return template only. Inputs
are a runtime certificate, mapped serialization data and two SLBC witnesses
with balanced continuations. No list of visits or machine execution premise. -/
set_option maxHeartbeats 1000000 in
theorem sbpfCfg_circuit_sat_refines_svm
    (invoke : Svm.Invoker) (env : Svm.ExecEnv) {elf : ByteArray}
    (rc : RuntimeCertificate env.features elf)
    (entry : rc.prog.entryPc = 0) (hi : rc.prog.insns = programText) (slots : rc.prog.numSlots = 3)
    (fm : Mapped env.features) {t : Svm.TxnCtx} {i : Svm.InstrInfo} {pk : Svm.Pubkey}
    (count : i.accounts.size ≤ Svm.maxInstrAccounts) (key : t.programKey? i = some pk)
    (res : Resolves t i) (small : (legacyBuf (.ofFeatures env.features) t i pk).size ≤ 2^32)
    (cu : Nat) (bound : cu < 2^63) (heap : env.heapSize ≤ Svm.heapMax)
    {sr : Svm.Serialized} (ok : Svm.serializeParameters (.ofFeatures env.features) t i false = .ok sr)
    {u v : Lane} (proof : Satisfied (slot rc.image 0) (slot rc.image 1) (slot rc.image 2)
      (arg env.features sr) (cu - Svm.heapCost env.heapSize) u v) :
    let cost := 2 + (v 8).toNat
    let vm := spaceVm rc.image rc.prog (shape env t i sr) (legacyBuf (.ofFeatures env.features) t i pk)
      (Int64.ofInt ((cu - Svm.heapCost env.heapSize : Nat) : Int))
    ∃ out sv, runFuel rc.prog defaultSyscallHandler cost vm = .halt .ok out ∧
      out.getReg 0 = UInt64.ofBitVec (v 8) ∧ out.mem = vm.mem ∧
      StateRel (rc.loaded.toProgram env.features) out sv ∧ sv.cu = (v 20).toNat ∧
      Svm.bpfExecute invoke env t i cu ⟨rc.loaded, rc.loaded.toProgram env.features⟩ false =
        Svm.bpfReturn (.ofFeatures env.features) sr t i false sv := by
  intro cost vm
  obtain ⟨ser, ho, mapped, _⟩ := serialize_mapped (.ofFeatures env.features) fm.vas fm.direct
    t i pk count key res
  rw [ok] at ho
  cases ho
  have hb : cu - Svm.heapCost env.heapSize < 2^63 := by omega
  obtain ⟨out, run, reg, mem, left⟩ := circuit_run proof hb rc.prog hi slots vm.mem
  have hvm : vm = start vm.mem (arg env.features sr) (cu - Svm.heapCost env.heapSize) := by
    unfold vm spaceVm MainnetBench.scenarioVm
    simp only [entry]
    rfl
  rw [← hvm] at run
  have hcost : (v 20).toNat + cost = cu - Svm.heapCost env.heapSize := (outputs proof hb).2
  have hn : 0 < cost := Nat.add_pos_left (by decide) _
  obtain ⟨sv, rel, _, units, exec⟩ := bpfExecute_return invoke env rc
    (Q := fun _ => True) (fun k => keyRel_default _ _ k _) (fun _ _ _ _ _ => trivial)
    ok (mapped.laid small) (sh := shape env t i sr) rfl mapped.space rfl
    (Nat.le_refl _) (Nat.le_refl _) cu cost bound heap (by omega) run left
  exact ⟨out, sv, run, reg, mem, rel, by omega, exec⟩

#assert_std_axioms link_values outputs circuit_run sbpfCfg_circuit_sat_refines_svm
end SolanaLift.Cfg.Branch

namespace SolanaLift.Cfg
open Receiver
set_option autoImplicit false

/-- A successful decoded receiver supplies its own table. The input is
fixed by loading, serialization, features and the public statement. The
conclusion includes exact tape consumption, unique order and post-state.
It covers a normal exit with either a zero or nonzero return register. -/
theorem sbpfCfg_receiver_refines_svm {j : Job} {elf : ByteArray} {k : Codec.Key}
    {w : Codec.Witness} {t : Table}
    (key : checkCfgKey k elf = true)
    (mapped : Path.Mapped j.env.features)
    (load : Svm.Elf.load (Svm.Elf.configFor j.env.features false) elf = .ok j.loaded)
    (valid : j.loaded.valid j.env.features false = true)
    (ser : Svm.serializeParameters (.ofFeatures j.env.features) j.txn j.ix false = .ok j.sr)
    (accepted : receive j k w = some t) :
    ∃ xs z, Execution j k w t xs z ∧
      Svm.bpfExecute j.invoke j.env j.txn j.ix j.cu j.ready false =
        Svm.bpfReturn (.ofFeatures j.env.features) j.sr z.ctx.txn j.ix false z.observe ∧
      z.observe.getReg 0 = w.exitCode ∧ z.observe.cu + w.used.toNat = w.budget.toNat ∧
      Image w true z.observe.mem := by
  have same := (checkCfgKey_emitted key).2.1
  have h := receive_accepted mapped (by rw [same]; exact load) valid ser accepted
  obtain ⟨_,_,xs,z,e⟩ := receiver_sound key h
  exact ⟨xs,z,e,e.result,e.ended.code,e.ended.units,e.ended.accounts⟩

/-- No two successful openings for this invocation can differ at exit,
including in saved frames, host context, account permissions or remaining CU. -/
theorem Execution.deterministic {j : Job} {k k' : Codec.Key} {w w' : Codec.Witness}
    {t t' : Table} {xs ys : List Visit} {z u : Cut}
    (a : Execution j k w t xs z) (b : Execution j k' w' t' ys u) :
    z.observe = u.observe ∧ z.ctx = u.ctx ∧ w.exitCode = w'.exitCode := by
  have eq := a.run.symm.trans b.run
  have vm := congrArg Svm.Outcome.vm eq
  have ctx := congrArg Svm.Outcome.env eq
  exact ⟨vm,ctx,a.ended.code.symm.trans ((congrArg (fun v : Svm.VmState => v.getReg 0) vm).trans b.ended.code)⟩

/-- Two different groupings of one invocation yield the same observed
terminal state at the computed table indices, even if the numbers of
regions differ. -/
theorem accepted_agree {j : Job} {k k' : Codec.Key} {w w' : Codec.Witness} {elf : ByteArray}
    {t t' : Table} (key : checkCfgKey k elf = true) (key' : checkCfgKey k' elf = true)
    (mapped : Path.Mapped j.env.features)
    (load : Svm.Elf.load (Svm.Elf.configFor j.env.features false) elf = .ok j.loaded)
    (valid : j.loaded.valid j.env.features false = true)
    (ser : Svm.serializeParameters (.ofFeatures j.env.features) j.txn j.ix false = .ok j.sr)
    (left : receive j k w = some t) (right : receive j k' w' = some t') :
    let z := t (visits k w).length
    let u := t' (visits k' w').length
    z.observe = u.observe ∧ z.ctx = u.ctx ∧ w.exitCode = w'.exitCode := by
  have a := receive_accepted mapped (by rw [(checkCfgKey_emitted key).2.1]; exact load) valid ser left
  have b := receive_accepted mapped (by rw [(checkCfgKey_emitted key').2.1]; exact load) valid ser right
  exact Execution.deterministic a.execution b.execution

#assert_std_axioms sbpfCfg_receiver_refines_svm Execution.deterministic accepted_agree
end SolanaLift.Cfg
