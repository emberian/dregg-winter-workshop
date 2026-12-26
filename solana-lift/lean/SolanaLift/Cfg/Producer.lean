-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Cfg.Sound

/-! A strict v3 ELF. Both loaders, the runtime verifier and both arms of
the branch are checked by the kernel. -/
namespace SolanaLift.Cfg.Branch.Example
open Trjitt.Sbpf SolanaLift.Refine SolanaLift.Path
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option autoImplicit false

def elf : ByteArray := ⟨#[
  127,69,76,70,2,1,1,0,0,0,0,0,0,0,0,0,
  3,0,247,0,1,0,0,0,0,0,0,0,1,0,0,0,
  64,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  3,0,0,0,64,0,56,0,1,0,0,0,0,0,0,0,
  1,0,0,0,1,0,0,0,120,0,0,0,0,0,0,0,
  0,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,
  24,0,0,0,0,0,0,0,24,0,0,0,0,0,0,0,
  8,0,0,0,0,0,0,0,85,2,1,0,0,0,0,0,
  183,0,0,0,1,0,0,0,149,0,0,0,0,0,0,0]⟩

def passed : Bool :=
  match certifyRuntime .all elf with
  | .ok _ => true
  | .error _ => false

theorem accepted : passed = true := by decide +kernel

def cert : RuntimeCertificate .all elf :=
  match h : certifyRuntime .all elf with
  | .ok c => c
  | .error _ => False.elim (by
      have ha := accepted
      unfold passed at ha
      rw [h] at ha
      contradiction)

def lanes (x : UInt64) := lanePair 0x10255 0x1000000b7 0x95 x.toBitVec 3 0x200001000
def front (x : UInt64) : Lane := fun j => (lanes x).1.getD j 0
def back (x : UInt64) : Lane := fun j => (lanes x).2.getD j 0

theorem fall : Satisfied 0x10255 0x1000000b7 0x95 0 3 (front 0) (back 0) := by
  refine ⟨valid_sound (ws := (lanes 0).1) ?_, valid_sound (ws := (lanes 0).2) ?_,
    ⟨rfl,rfl⟩, List.Perm.refl _, ⟨rfl,rfl,rfl,rfl,rfl⟩⟩ <;> decide +kernel

theorem jump : Satisfied 0x10255 0x1000000b7 0x95 1 3 (front 1) (back 1) := by
  refine ⟨valid_sound (ws := (lanes 1).1) ?_, valid_sound (ws := (lanes 1).2) ?_,
    ⟨rfl,rfl⟩, List.Perm.refl _, ⟨rfl,rfl,rfl,rfl,rfl⟩⟩ <;> decide +kernel

#assert_std_axioms accepted cert fall jump

def env : Svm.ExecEnv :=
  {features := .all, sysvars := {}, epochStakes := .unavailable, slot := 0}

def ix : Svm.InstrInfo := ⟨0, #[⟨1,0,true,false⟩], ⟨#[7]⟩⟩

def tx : Svm.TxnCtx :=
  {keys := #[.bpfLoader, .zero]
   accounts := #[⟨1,elf,.bpfLoaderUpgradeable,true⟩, ⟨1,⟨#[9]⟩,.bpfLoader,false⟩]
   stack := [⟨ix,1⟩]}

theorem resolves : Resolves tx ix := by
  intro i hi _
  change i < 1 at hi
  have : i = 0 := by omega
  subst i
  exact ⟨rfl,rfl⟩

def offset : UInt64 := 0x400000000 + 10360

theorem actual : Satisfied 0x10255 0x1000000b7 0x95 offset 3 (front offset) (back offset) := by
  refine ⟨valid_sound (ws := (lanes offset).1) ?_, valid_sound (ws := (lanes offset).2) ?_,
    ⟨rfl,rfl⟩, List.Perm.refl _, ⟨rfl,rfl,rfl,rfl,rfl⟩⟩ <;> decide +kernel

theorem mapped_execution (invoke : Svm.Invoker) :
    ∃ sr out sv, Svm.serializeParameters (.ofFeatures env.features) tx ix false = .ok sr ∧
      runFuel cert.prog defaultSyscallHandler 2
        (spaceVm cert.image cert.prog (shape env tx ix sr)
          (legacyBuf (.ofFeatures env.features) tx ix .bpfLoader) 3) = .halt .ok out ∧
      out.getReg 0 = 0 ∧ sv.cu = 1 ∧
      Svm.bpfExecute invoke env tx ix 3 ⟨cert.loaded, cert.loaded.toProgram env.features⟩ false =
        Svm.bpfReturn (.ofFeatures env.features) sr tx ix false sv := by
  have count : ix.accounts.size ≤ Svm.maxInstrAccounts := by decide
  have key : tx.programKey? ix = some .bpfLoader := rfl
  obtain ⟨sr,ok,_,ha,_⟩ := serialize_mapped (.ofFeatures env.features) rfl rfl tx ix
    .bpfLoader count key resolves
  have small : (legacyBuf (.ofFeatures env.features) tx ix .bpfLoader).size ≤ 2^32 := by
    rw [legacyBuf_size]
    decide +kernel
  have addr : arg env.features sr = offset := by
    rw [legacyRecords_size'] at ha
    change UInt64.ofNat sr.instrDataAddr = _
    rw [ha]
    rfl
  have sat : Satisfied (slot cert.image 0) (slot cert.image 1) (slot cert.image 2)
      (arg env.features sr) (3 - Svm.heapCost env.heapSize) (front offset) (back offset) := by
    rw [addr]
    rw [show slot cert.image 0 = 0x10255 by decide +kernel,
        show slot cert.image 1 = 0x1000000b7 by decide +kernel,
        show slot cert.image 2 = 0x95 by decide +kernel]
    exact actual
  obtain ⟨out,sv,run,code,_,_,left,exec⟩ := sbpfCfg_circuit_sat_refines_svm invoke env cert
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨rfl,rfl⟩ count key resolves small 3 (by decide) (by decide) ok sat
  exact ⟨sr,out,sv,ok,run,code,left,exec⟩

#assert_std_axioms actual mapped_execution
end SolanaLift.Cfg.Branch.Example
