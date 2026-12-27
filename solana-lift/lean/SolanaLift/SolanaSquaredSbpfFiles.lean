-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Refine.Loaded
import PanZk.Zkvm.SbpfSparseSound.CounterRun
import PanZk.Zkvm.SbpfSparseSound.TokenRun

/-!
# Which certified ELFs the kernel's runs are about

`isCounter rc` and `isToken rc` decide that a certified ELF is the program of `CounterRun.counterRun` or has the slots of
`TokenRun.tokenRun`. `solana-deployed-runs` evaluates them on the two files. The module imports no witness: a compiled program
evaluates the constants of all it imports when it starts.
-/

namespace SolanaLift.SolanaSquared.SbpfFiles

open Trjitt SolanaLift.Refine
open PanZk.Zkvm PanZk.Zkvm.SbpfWordSem
open PanZk.Zkvm.SbpfSparseSound PanZk.Zkvm.SbpfSparseSound.CounterRun

set_option autoImplicit false

/-- The features of a runtime that copies the accounts into one input buffer. -/
def legacy : Svm.FeatureSet :=
  { active := fun g =>
      g != .virtual_address_space_adjustments &&
      g != .account_data_direct_mapping &&
      g != .direct_account_pointers_in_program_input &&
      g != .provide_instruction_data_offset_in_vm_r2 }

/-! ## The program -/

def hasCalls {f : Svm.FeatureSet} {elf : ByteArray} (rc : RuntimeCertificate f elf) : Bool :=
  rc.prog.insns.any fun o => match o with
    | some (.callImm _) | some (.callReg _) => true
    | _ => false

/-- The certified program has the counter's text, read-only data, entry and layout. -/
structure IsCounter {f : Svm.FeatureSet} {elf : ByteArray} (rc : RuntimeCertificate f elf) : Prop where
  size : rc.image.text.size / 8 = 2470
  code : counterCode = (List.range (rc.image.text.size / 8)).map fun i =>
    (Trjitt.Sbpf.readU64LE rc.image.text (8 * i)).toBitVec
  entry : rc.prog.entryPc = 553
  version : rc.image.version = .v3
  rodata : rc.loaded.rodataSz = 344
  ro : counterRo = (List.range 344).map fun k => ((rc.loaded.image.extract 0 rc.loaded.rodataSz).get! k).toBitVec
  pversion : rc.prog.version = .v3
  slots : rc.prog.numSlots = 2470
  insns : rc.prog.insns.size = 2470
  textVaddr : rc.prog.cfg.textVaddr.toBitVec = 0x100000000#64
  depth : rc.prog.cfg.maxCallDepth = SbpfWordSem.maxCallDepth
  frame : rc.prog.cfg.stackFrameSize = SbpfWordSem.frameSize
  gaps : rc.prog.cfg.enableStackFrameGaps = false
  stackGaps : (rc.loaded.toProgram f).memCfg.stackGaps = false
  calls : hasCalls rc = true

def isCounter {f : Svm.FeatureSet} {elf : ByteArray} (rc : RuntimeCertificate f elf) : Bool :=
  decide (rc.image.text.size / 8 = 2470) &&
  decide (counterCode = (List.range (rc.image.text.size / 8)).map fun i =>
    (Trjitt.Sbpf.readU64LE rc.image.text (8 * i)).toBitVec) &&
  decide (rc.prog.entryPc = 553) && decide (rc.image.version = .v3) && decide (rc.loaded.rodataSz = 344) &&
  decide (counterRo = (List.range 344).map fun k =>
    ((rc.loaded.image.extract 0 rc.loaded.rodataSz).get! k).toBitVec) &&
  decide (rc.prog.version = .v3) && decide (rc.prog.numSlots = 2470) && decide (rc.prog.insns.size = 2470) &&
  decide (rc.prog.cfg.textVaddr.toBitVec = 0x100000000#64) &&
  decide (rc.prog.cfg.maxCallDepth = SbpfWordSem.maxCallDepth) &&
  decide (rc.prog.cfg.stackFrameSize = SbpfWordSem.frameSize) && !rc.prog.cfg.enableStackFrameGaps &&
  !(rc.loaded.toProgram f).memCfg.stackGaps && hasCalls rc

theorem isCounter_sound {f : Svm.FeatureSet} {elf : ByteArray} {rc : RuntimeCertificate f elf} (h : isCounter rc = true) :
    IsCounter rc := by
  simp only [isCounter, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩

/-- The hypotheses of `tokenRun_proves`, and the entry and the text's address that `tokenRun` has. -/
def isToken {f : Svm.FeatureSet} {elf : ByteArray} (rc : RuntimeCertificate f elf) : Bool :=
  let word (i : Nat) := (Trjitt.Sbpf.readU64LE rc.image.text (8 * i)).toBitVec
  rc.image.text.size == 8 * TokenRun.tokenLen && rc.loaded.rodataSz == TokenRun.tokenRoLen && rc.prog.entryPc == 225 &&
    rc.prog.cfg.textVaddr == 0x100000120 && TokenRun.tokenSlots.all fun s => word s.1 == s.2

#assert_std_axioms isCounter_sound

end SolanaLift.SolanaSquared.SbpfFiles
