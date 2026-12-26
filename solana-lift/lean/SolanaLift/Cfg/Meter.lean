-- SPDX-License-Identifier: AGPL-3.0-or-later
import Trjitt.SbpfSem
import Dsig.Tactics.StdAxioms

namespace SolanaLift.Cfg
open Trjitt.Sbpf

/-- Stored units are the architectural count minus the prepaid suffix.
A tree edge spends one prepaid unit. Chords reconcile the two suffixes. -/
structure SkewMeter where
  balance : Int64
  pot : Nat

namespace SkewMeter

def units (m : SkewMeter) := m.balance + Int64.ofNat m.pot
def settle (m : SkewMeter) : SkewMeter := ⟨m.units, 0⟩

def reserve (cu : Int64) (cost : Nat) : Option SkewMeter :=
  if cost ≤ cu.toInt then some ⟨cu - Int64.ofNat cost, cost⟩ else none

theorem reserve_ok (cu : Int64) (n : Nat) (m : SkewMeter) (h : reserve cu n = some m) :
    m.units = cu ∧ m.pot = n ∧ n ≤ cu.toInt := by
  unfold reserve at h
  split at h
  · cases h
    exact ⟨by simp [units], rfl, ‹_›⟩
  · contradiction

theorem miss (cu : Int64) (n : Nat) : reserve cu n = none ↔ cu.toInt < n := by
  simp [reserve]

def chord (a b : Nat) : Int := 1 + (b : Int) - a

theorem tree (n : Nat) : chord (n+1) n = 0 := by unfold chord; omega

theorem telescope (a b c : Nat) : chord a b + chord b c = 2 + (c : Int) - a := by
  unfold chord
  omega

def edge (m : SkewMeter) (next : Nat) : SkewMeter :=
  ⟨m.units - 1 - Int64.ofNat next, next⟩

theorem charge (m : SkewMeter) (next : Nat) : (m.edge next).units = m.units - 1 := by
  simp [units, edge]

/-- The cold interpreter sees every field of the exact state, including
the fault fields and the PC of a failing syscall. -/
def handoff (m : SkewMeter) (s : VmState) := {s with cu := m.settle.balance}

theorem handoff_reserve (p : VerifiedProgram) (sys : SyscallHandler) (s : VmState)
    (cost : Nat) (m : SkewMeter) (h : reserve s.cu cost = some m) :
    stepInsn p sys (handoff m s) = stepInsn p sys s := by
  simp [handoff, settle, (reserve_ok _ _ _ h).1]

theorem exhausted (p : VerifiedProgram) (sys : SyscallHandler) (s : VmState)
    (h : s.cu ≤ 0) : stepInsn p sys s = .halt .outOfCompute s := by
  simp [stepInsn, h]

end SkewMeter

def mayDivide : AluOp → Bool
  | .div | .mod | .sdiv | .smod => true
  | _ => false

/-- No slack can pass a fault point, frame change or external effect. -/
def barrier : Insn → Bool
  | .alu64Imm op d _ | .alu64Reg op d _ | .alu32Imm op d _ | .alu32Reg op d _ =>
    mayDivide op || d == 10
  | .lddw d _ | .endian _ d => d == 10
  | .ldx .. | .stx .. | .stImm .. | .callImm .. | .callReg .. | .exit | .callSyscall .. => true
  | _ => false

def potential (p : VerifiedProgram) (pc : Nat) : Nat → Nat
  | 0 => 0
  | n+1 =>
    match p.insns[pc]? with
    | some (some i) =>
      if barrier i then 0 else if i.isBlockTerminator then 1
      else 1 + potential p (pc+i.slots) n
    | _ => 0

theorem potential_zero {p : VerifiedProgram} {pc : Nat} {i : Insn}
    (hi : p.insns[pc]? = some (some i)) (h : barrier i = true) (n : Nat) :
    potential p pc n = 0 := by cases n <;> simp [potential, hi, h]

theorem potential_tree {p : VerifiedProgram} {pc : Nat} {i : Insn}
    (hi : p.insns[pc]? = some (some i)) (h : barrier i = false)
    (ht : i.isBlockTerminator = false) (n : Nat) :
    SkewMeter.chord (potential p pc (n+1)) (potential p (pc+i.slots) n) = 0 := by
  rw [potential, hi]
  simp [h, ht, Nat.add_comm 1, SkewMeter.tree]

#assert_std_axioms potential_zero potential_tree SkewMeter.charge SkewMeter.handoff_reserve
end SolanaLift.Cfg
