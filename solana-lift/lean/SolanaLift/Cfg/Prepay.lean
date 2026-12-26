-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Cfg.Superblock
import Trjitt.Analysis.Domain

/-! Execute a prepaid prefix without materializing the architectural CU at
each opcode. The residual operation receives one dummy unit. The bank stays
unchanged along a tree edge. A target mismatch, fault, barrier or fuel limit
reconstructs the exact remaining count before yielding control. -/
namespace SolanaLift.Cfg
open Trjitt.Sbpf Trjitt.Decompile
set_option autoImplicit false
set_option maxRecDepth 4096

private def replaceCU (u : Int64) : StepOutcome → StepOutcome
  | .halt c t => .halt c {t with cu := u}
  | .cont t => .cont {t with cu := u}

set_option maxHeartbeats 1000000 in
private theorem silent_lower (p : VerifiedProgram) (sys : SyscallHandler) (s : VmState)
    (u : Int64) (i : Insn)
    (hlt : s.pc < p.numSlots) (hb : (barrier i || i.isBlockTerminator) = false) (hu : ¬ u ≤ 0) :
    lower p (some i) sys {s with cu := u} =
      replaceCU (u-1) (lower p (some i) sys {s with cu := 1}) := by
  cases i <;> simp only [barrier, Insn.isBlockTerminator, Bool.or_true, Bool.true_or] at hb <;> try contradiction
  all_goals
    simp only [lower, Nat.not_le.mpr hlt, hu, show ¬ (1 : Int64) ≤ 0 by decide,
      ↓reduceIte, VmState.getReg, VmState.setReg, replaceCU]
  all_goals split <;> rfl

set_option maxHeartbeats 1000000 in
private theorem silent (p : VerifiedProgram) (sys : SyscallHandler) (s : VmState)
    (u : Int64) (i : Insn) (hi : p.insns[s.pc]! = some i)
    (hlt : s.pc < p.numSlots) (hb : (barrier i || i.isBlockTerminator) = false) (hu : ¬ u ≤ 0) :
    stepInsn p sys {s with cu := u} =
      replaceCU (u-1) (lower p (some i) sys {s with cu := 1}) := by
  rw [← fetch_eq, ← lower_eq]
  change lower p p.insns[s.pc]! sys {s with cu := u} = _
  rw [hi]
  exact silent_lower _ _ _ _ _ hlt hb hu

def credit (bank : Int64) (k : Nat) := bank + Int64.ofNat k

private theorem spend (bank : Int64) (k : Nat) : credit bank (k+1) - 1 = credit bank k := by
  apply Int64.toBitVec_inj.mp
  simp [credit, ← BitVec.add_assoc, BitVec.add_sub_cancel]

def prepaid (book : SbpfCfgBook) (sys : SyscallHandler) (bank : Int64) :
    Nat → Nat → VmState → List Row → StepOutcome
  | 0, k, s, _ => .halt .outOfCompute {s with cu := credit bank k}
  | n+1, k+1, s, r :: rs =>
    if r.pc = s.pc ∧ s.pc < book.program.numSlots ∧
      book.program.insns[s.pc]! = some r.op ∧ (barrier r.op || r.op.isBlockTerminator) = false then
      match lower book.program (some r.op) sys {s with cu := 1} with
      | .halt c t => .halt c {t with cu := credit bank k}
      | .cont t => prepaid book sys bank n k t rs
    else runCfg book sys (n+1) {s with cu := credit bank (k+1)} []
  | n+1, k, s, _ => runCfg book sys (n+1) {s with cu := credit bank k} []

theorem prepaid_eq (book : SbpfCfgBook) (sys : SyscallHandler) (bank : Int64)
    (n k : Nat) (s : VmState) (rs : List Row) (hu : k ≤ (credit bank k).toInt) :
    prepaid book sys bank n k s rs =
      runFuel book.program sys n {s with cu := credit bank k} := by
  induction n generalizing k s rs with
  | zero => rfl
  | succ n ih =>
    cases k with
    | zero => cases rs <;> exact runCfg_eq ..
    | succ k =>
      cases rs with
      | nil => exact runCfg_eq ..
      | cons r rs =>
        rw [prepaid]
        split
        · rename_i ok
          have pos : 1 ≤ (credit bank (k+1)).toInt := by omega
          have rem : k ≤ (credit bank k).toInt := by
            rw [← spend, Trjitt.Analysis.cu_pred_toInt _ pos]
            omega
          rw [runFuel, silent _ _ _ _ r.op ok.2.2.1 ok.2.1 ok.2.2.2
            (by rw [Int64.le_iff_toInt_le, Int64.toInt_zero]; omega), spend]
          cases lower book.program (some r.op) sys {s with cu := 1} with
          | halt => rfl
          | cont t => exact ih k t rs rem
        · exact runCfg_eq ..

def enter (book : SbpfCfgBook) (sys : SyscallHandler) (fuel : Nat) (s : VmState)
    (rows : List Row) : StepOutcome :=
  match SkewMeter.reserve s.cu ((rows.head?.map Row.pot).getD 0) with
  | some m => prepaid book sys m.balance fuel m.pot s rows
  | none => runCfg book sys fuel s []

theorem enter_eq (book : SbpfCfgBook) (sys : SyscallHandler) (fuel : Nat) (s : VmState)
    (rows : List Row) :
    enter book sys fuel s rows = runFuel book.program sys fuel s := by
  unfold enter
  split
  · rename_i m h
    obtain ⟨eq,pot,le⟩ := SkewMeter.reserve_ok _ _ _ h
    change credit m.balance m.pot = s.cu at eq
    rw [prepaid_eq _ _ _ _ _ _ _ (by rw [eq, pot]; exact le), eq]
  · exact runCfg_eq ..

#assert_std_axioms prepaid_eq enter_eq
end SolanaLift.Cfg
