-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Cfg.Fallback
import SolanaLift.Cfg.Handover

/-! Static instruction scheduling. Verification supplies the block boundaries.
Rows are staged before an invocation. An unmatched continuation uses the
residual dispatcher at its actual PC, including calls into the middle of a row. -/
namespace SolanaLift.Cfg
open Trjitt.Sbpf Trjitt.Decompile
set_option autoImplicit false

structure Row where
  pc : Nat
  op : Insn
  pot : Nat
  deriving Inhabited

structure Superblock where
  head : BasicBlock
  rows : List Row
  /-- A forward conditional which skips one fallthrough block. -/
  joinPc : Option Nat
  deriving Inhabited

def rowsAt (p : VerifiedProgram) (stop : Nat) : Nat → Nat → List Row
  | 0, _ => []
  | n+1, pc =>
    if pc ≥ stop then [] else
    match p.insns[pc]? with
    | some (some i) =>
      let r := Row.mk pc i (potential p pc (n+1))
      if i.isBlockTerminator then [r] else r :: rowsAt p stop n (pc+i.slots)
    | _ => []

def conditionalTarget (pc : Nat) : Insn → Option Nat
  | .jcc64Imm _ _ off _ | .jcc64Reg _ _ _ off
  | .jcc32Imm _ _ off _ | .jcc32Reg _ _ _ off => some (jumpTargetPc pc off)
  | _ => none

def schedule (p : VerifiedProgram) (b : BasicBlock) : Superblock := Id.run do
  let head := rowsAt p b.endPc b.insnCount b.startPc
  let straight : Superblock := ⟨b, head, none⟩
  let some r := head.getLast? | return straight
  let some target := conditionalTarget r.pc r.op | return straight
  let some (some index) := p.pcToBlock[b.endPc]? | return straight
  let some arm := p.blocks[index]? | return straight
  unless arm.startPc == b.endPc && arm.endPc == target && b.endPc < target do return straight
  let tail := rowsAt p target arm.insnCount b.endPc
  let some last := tail.getLast? | return straight
  unless !last.op.isBlockTerminator && last.pc + last.op.slots == target do return straight
  return ⟨b, head ++ tail, some target⟩

structure SbpfCfgBook where
  program : VerifiedProgram
  blocks : Array Superblock
  fast : Option Kind.HGraph

def compile (p : VerifiedProgram) (fast : Option Kind.HGraph := none) : SbpfCfgBook :=
  ⟨p, p.blocks.map (schedule p), fast⟩

theorem static_cover (p : VerifiedProgram) (fast : Option Kind.HGraph) :
    (compile p fast).blocks.size = p.blocks.size ∧
    ∀ i : Nat, (compile p fast).blocks[i]? = p.blocks[i]?.map (schedule p) := by
  simp [compile]

def selectRows (book : SbpfCfgBook) (pc : Nat) : List Row := Id.run do
  let some (some i) := book.program.pcToBlock[pc]? | return []
  let some b := book.blocks[i]? | return []
  if b.head.startPc == pc then return b.rows
  return []

/-- The same guard protects an optional specialization and the static schedule.
A stale opcode or insufficient credit falls through at the current state.
Only a non-barrier row with prepaid credit can remain on the straight path. -/
def dispatch (p : VerifiedProgram) (sys : SyscallHandler) (s : VmState)
    (rows : List Row) : StepOutcome × List Row := Id.run do
  let cold := (R_univ p sys s, [])
  let r :: tail := rows | return cold
  unless r.pc = s.pc ∧ s.pc < p.numSlots ∧ p.insns[s.pc]! = some r.op ∧
    barrier r.op = false do return cold
  let some meter := SkewMeter.reserve s.cu r.pot | return cold
  return (lower p (some r.op) sys (meter.handoff s), tail)

theorem dispatch_eq (p : VerifiedProgram) (sys : SyscallHandler) (s : VmState)
    (rows : List Row) : (dispatch p sys s rows).1 = stepInsn p sys s := by
  cases rows with
  | nil => exact universal_step ..
  | cons r tail =>
    simp only [dispatch, Id.run, pure]
    split
    · rename_i ok
      cases h : SkewMeter.reserve s.cu r.pot with
      | none => exact universal_step ..
      | some m =>
        change lower p (some r.op) sys (m.handoff s) = _
        rw [← ok.2.2.1, lower_eq, ← show (m.handoff s).pc = s.pc from rfl,
          fetch_eq, SkewMeter.handoff_reserve p sys s _ _ h]
    · exact universal_step ..

def runCfg (book : SbpfCfgBook) (sys : SyscallHandler) :
    Nat → VmState → List Row → StepOutcome
  | 0, s, _ => .halt .outOfCompute s
  | n+1, s, pending =>
    let rows := if pending.isEmpty then selectRows book s.pc else pending
    let res := dispatch book.program sys s rows
    match res.1 with
    | .halt c t => .halt c t
    | .cont t => runCfg book sys n t res.2

theorem runCfg_eq (book : SbpfCfgBook) (sys : SyscallHandler) (n : Nat)
    (s : VmState) (rows : List Row) :
    runCfg book sys n s rows = runFuel book.program sys n s := by
  induction n generalizing s rows with
  | zero => rfl
  | succ n ih =>
    rw [runCfg, runFuel]
    simp only [dispatch_eq, ih]
    cases stepInsn book.program sys s <;> rfl

#assert_std_axioms static_cover dispatch_eq runCfg_eq
end SolanaLift.Cfg
