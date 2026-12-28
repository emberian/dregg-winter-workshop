-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SbpfZkExec.CallBookJoin
import SolanaLift.Refine.SysvarKeys
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceAsksTape

/-!
# Replay of the two recorded rent syscalls

The cache belongs to the execution environment. The tape supplies no
authority to set its contents. A typed getter writes into a stack or heap
slot, as required by the runtime refinement for that getter.
-/

namespace SolanaLift.SolanaSquared.SbpfGeneral.Rent

open Trjitt Svm SolanaLift.SbpfZkExec SolanaLift.Cpi
open PanZk.Zkvm PanZk.Zkvm.SbpfSysvarRecord
open PanZk.Zkvm.SbpfWordSem (CallRecord St Sys SysCfg Cfg builtinSys sysGetRent sysGetSysvar
  inputBase sysvarOutOk recordSys runRec tapeSys)
open PanZk.Zkvm.SbpfChipletSound (isRecorded servedSys)
open PanZk.Zkvm.SolanaSquared.SbpfEvidence (RentRecord rentBytes rentBytes_length)

set_option autoImplicit false

def config (env : ExecEnv) (prog : Sbpf.VerifiedProgram) : SvmSyscalls.SyscallCfg :=
  { SvmSyscalls.SyscallCfg.ofProgram prog with
    sysvars := Refine.tableOf env.sysvars
    paramAddrRestrict := env.features.active .syscall_parameter_address_restrictions }

structure Bank (env : ExecEnv) : Prop where
  coherent : env.sysvars.Coherent
  rent : env.sysvars.byId Pubkey.sysvarRent.bytes =
    some (ofByteList rentBytes)
  enabled : env.features.active .get_sysvar_syscall_enabled = true

/-- In addition to the cells checked by the book, respect the bank's
parameter-address restriction for the destination of a slice getter. -/
structure Allowed (env : ExecEnv) (r : CallRecord) : Prop where
  record : RentRecord r
  typed : r.hash = sysGetRent → (r.args.getD 0 0#64).toNat < inputBase.toNat
  slice : r.hash = sysGetSysvar → env.features.active .syscall_parameter_address_restrictions = true →
    (r.args.getD 1 0#64).toNat < inputBase.toNat

variable {env : ExecEnv} {cfg : Cfg} {sc : SysCfg} {ro : SbpfWordSem.Bytes}
  {prog : Sbpf.VerifiedProgram} {r : CallRecord}

theorem Bank.table (b : Bank env) (prog : Sbpf.VerifiedProgram) :
    SbpfWordSem.sysvarFind (sysCfgOf (config env prog)).sysvars SbpfWordSem.sysvarRentId =
      some rentBytes := by
  have t := sysvarFind_refines Pubkey.sysvarRent.bytes (Refine.tableOf env.sysvars)
  rw [Refine.find_tableOf, b.rent, Option.map_some, show byteList (ofByteList rentBytes) = rentBytes by
    simp [byteList, ofByteList, byteArray_toList, Function.comp_def]] at t
  have key : byteList Pubkey.sysvarRent.bytes = SbpfWordSem.sysvarRentId := by
    rw [← Refine.rentId_eq, byteList, byteArray_toList]
    decide
  rw [key] at t
  exact t

theorem Allowed.answer (a : Allowed env r) (cfg : Cfg) (prog : Sbpf.VerifiedProgram) :
    AnswersRent cfg (sysCfgOf (config env prog)) rentBytes r := by
  apply a.record.answersRent (a.record.aligned rfl)
  change (true && !(env.features.active .syscall_parameter_address_restrictions &&
    decide (inputBase ≤ r.args.getD (if r.hash = sysGetRent then 0 else 1) 0#64))) = true
  by_cases eq : r.hash = sysGetRent
  · have lt := a.typed eq
    simp [eq, BitVec.le_def]
    exact Or.inr lt
  · have key : r.hash = sysGetSysvar := by
      cases a.record with
      | typed => exact absurd rfl eq
      | get => rfl
    by_cases on : env.features.active .syscall_parameter_address_restrictions = true
    · simp [eq, on, BitVec.le_def]
      exact a.slice key on
    · simp [on]

/-- A recorded question can execute only one of the two getters. -/
def ask (cfg : Cfg) (sc : SysCfg) (ro : SbpfWordSem.Bytes) : Sys := fun h s =>
  if (h = sysGetRent ∧ (s.regs 1).toNat < inputBase.toNat) ∨ h = sysGetSysvar then
    builtinSys cfg sc ro h s
  else none

def replay (cfg : Cfg) (sc : SysCfg) (ro : SbpfWordSem.Bytes) : Sys :=
  withRuntime (ask cfg sc ro) (servedSys cfg sc ro)

theorem replay_run (b : Bank env) {code : Word → Word} {fuel : Nat} {s out : St}
    {tape : List CallRecord} (allowed : ∀ r ∈ tape, Allowed env r)
    (run : runRec cfg code ro isRecorded (servedSys cfg (sysCfgOf (config env prog)) ro)
      fuel s tape = some out) :
    runRec cfg code ro isInvocation (replay cfg (sysCfgOf (config env prog)) ro)
      fuel s [] = some out := by
  have empty : (tape.filter fun r => isInvocation r.hash) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r hr
    cases (allowed r hr).record
    · change ¬ isInvocation sysGetRent = true; decide
    · change ¬ isInvocation sysGetSysvar = true; decide
  unfold replay
  rw [← empty]
  refine runRec_asks _ _ _ _ (fun r hr => Or.inr ?_) run
  intro t t' h
  have a := allowed r hr
  have ans := a.answer cfg prog
  have ok := answer_is_builtin ans (b.table prog) rentBytes_length h
  have good : (r.hash = sysGetRent ∧ (t.regs 1).toNat < inputBase.toNat) ∨ r.hash = sysGetSysvar := by
    rcases ans with whole | part
    · have eq : r.args.getD 0 0#64 = t.regs 1 := by
        unfold recordSys at h
        split at h
        · rename_i test
          rw [← test.1]; rfl
        · cases h
      exact Or.inl ⟨whole.hash, eq ▸ a.typed whole.hash⟩
    · exact Or.inr part.hash
  exact (if_pos good).trans ok

theorem nil_run {code : Word → Word} {base : Sys} {fuel : Nat} {s out : St}
    (run : runRec cfg code ro isInvocation base fuel s [] = some out) :
    SbpfWordSem.run cfg code ro (tapeSys cfg ro isInvocation base none) fuel s = some out := by
  induction fuel generalizing s with
  | zero => cases run
  | succ n ih =>
    rw [runRec] at run
    rw [SbpfWordSem.run]
    cases e : SbpfWordSem.step cfg code ro (tapeSys cfg ro isInvocation base none) s with
    | none => simp [e] at run
    | some x =>
      cases x with
      | exit s' => simpa [e] using run
      | cont s' => apply ih; simpa [e] using run

open Trjitt.SvmSyscalls (SYS_SOL_GET_RENT_SYSVAR SYS_SOL_GET_SYSVAR solanaBuiltinSyscallHandler)

def handler (c : SvmSyscalls.SyscallCfg) : Sbpf.SyscallHandler := fun k =>
  if k = SYS_SOL_GET_RENT_SYSVAR ∨ k = SYS_SOL_GET_SYSVAR then
    Refine.svOnFrame c.vm (solanaBuiltinSyscallHandler c) k
  else callerHandler c k

variable {c : SvmSyscalls.SyscallCfg} {s out : St} {j : Sbpf.VmState}

private theorem typed_frame (hok : CfgOk cfg) (hgaps : c.vm.enableStackFrameGaps = cfg.gaps)
    (hframe : c.vm.stackFrameSize = SbpfWordSem.frameSize) (h : StRel cfg ro s j)
    (lt : (s.regs 1).toNat < inputBase.toNat)
    (hs : builtinSys cfg sc ro sysGetRent s = some out) :
    Refine.onFrame c.vm j (j.getReg 1) 24 = true := by
  change SbpfWordSem.sysTyped cfg sc SbpfWordSem.sysvarRentId 17 24 124#64 s = _ at hs
  obtain ⟨_, _, hs⟩ := Option.bind_eq_some_iff.mp hs
  simp only [Option.ite_none_left_eq_some] at hs
  obtain ⟨d, _, hs⟩ := Option.bind_eq_some_iff.mp hs.2
  simp only [Option.ite_none_left_eq_some] at hs
  have len : d.length = 17 := Decidable.not_not.mp hs.1
  obtain ⟨_, hw, _⟩ := Option.bind_eq_some_iff.mp hs.2
  have arg : (j.getReg 1).toBitVec = s.regs 1 := h.reg_bv (r := 1) (by decide)
  have ram : SbpfWordSem.ramOk cfg (j.getReg 1).toBitVec (24 : UInt64).toNat = true := by
    rw [arg]
    unfold SbpfWordSem.writeSlice at hw
    rw [List.length_append, len, List.length_replicate] at hw
    split at hw
    · contradiction
    · split at hw
      · assumption
      · cases hw
  unfold Refine.onFrame SvmSyscalls.locateWrite
  rcases slice_cases hok hgaps hframe h.mem (by decide) (.inl ram) with
    ⟨_, e⟩ | ⟨a, e, ⟨b, _⟩ | ⟨b, f, ⟨_, g⟩ | ⟨cc, _⟩⟩⟩
  · rw [e]
  · rw [arg] at b
    exact absurd (inRegion_iff.mp b).1 (Nat.not_le.mpr lt)
  · rw [e, f, g]
  · unfold SbpfWordSem.ramOk at ram
    rw [a, b, cc] at ram
    contradiction

theorem sysRel (hok : CfgOk cfg) (hgaps : c.vm.enableStackFrameGaps = cfg.gaps)
    (hframe : c.vm.stackFrameSize = SbpfWordSem.frameSize) (hsc : SysCfgRel sc c) :
    SysRel cfg ro (tapeSys cfg ro isInvocation (replay cfg sc ro) none) (handler c) := by
  intro k s out j rel hs
  unfold tapeSys at hs
  split at hs
  · cases hs
  unfold replay withRuntime at hs
  split at hs
  · unfold ask at hs
    split at hs
    case isFalse => cases hs
    rename_i good
    obtain ⟨j', ok, rel'⟩ := builtinSys_refines hok hgaps hframe hsc k s out j rel hs
    refine ⟨j', ?_, rel'⟩
    rcases good with ⟨rfl, lt⟩ | rfl
    · have on := typed_frame hok hgaps hframe rel lt hs
      change handler c SYS_SOL_GET_RENT_SYSVAR j = _
      rw [handler, if_pos (Or.inl rfl), Refine.svOnFrame, if_pos (Or.inr rfl)]
      rw [show Refine.typedLen SYS_SOL_GET_RENT_SYSVAR = 24 from rfl, if_pos on]
      exact ok
    · change handler c SYS_SOL_GET_SYSVAR j = _
      rw [handler, if_pos (Or.inr rfl), Refine.svOnFrame_ne (by decide) (by decide)]
      exact ok
  · have outside : ¬ (UInt32.ofBitVec k = SYS_SOL_GET_RENT_SYSVAR ∨
        UInt32.ofBitVec k = SYS_SOL_GET_SYSVAR) := by
      rename_i no
      intro e
      apply no
      rcases e with e | e
      · rw [show k = sysGetRent from congrArg UInt32.toBitVec e]; decide
      · rw [show k = sysGetSysvar from congrArg UInt32.toBitVec e]; decide
    rw [handler, if_neg outside]
    exact caller_sysRel hok hgaps hframe hsc k s out j rel (served_caller hs)

#assert_std_axioms Bank.table Allowed.answer replay_run nil_run sysRel

end SolanaLift.SolanaSquared.SbpfGeneral.Rent
