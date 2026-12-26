-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Cfg.Export
import SolanaLift.Cfg.Checked

/-! Test the checked decoder on the emitted branch groups. The jump skips
the MOV slot, so each of the two regions consumes one instruction. -/
namespace SolanaLift.Cfg.Branch.Example
open Receiver
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

/-- Project the enabled queries with the wire IDs of the registered regions. -/
def exportedText (j : Nat) : List (UInt64 × UInt64) :=
  (lookups (regions 0x10255 0x1000000b7 0x95)[j]! output.groups[j]!).filterMap fun
    | [en, pc, word] =>
      if en = 1 then some (UInt64.ofBitVec pc, UInt64.ofBitVec word) else none
    | _ => none

theorem exportedText_eq :
    exportedText 0 = [(0, 0x10255), (1, 0x1000000b7)] ∧ exportedText 1 = [(2, 0x95)] := by
  unfold exportedText
  rw [exported_ports.text.1, exported_ports.text.2]
  exact ⟨rfl, rfl⟩

def loadedProgram : Svm.Program := cert.loaded.toProgram env.features

theorem loadedProgram_eq :
    loadedProgram.version = .v3 ∧ loadedProgram.text = #[0x10255, 0x1000000b7, 0x95] ∧
    loadedProgram.entryPc = 0 ∧ output.budget = 3 ∧ output.initialR2 = offset := by
  decide +kernel

private theorem missingSlot {p : Svm.Program} {h : Svm.SyscallHandler Svm.InvokeCtx}
    {v : Svm.VmState} {x : Svm.InvokeCtx} {text : List (UInt64 × UInt64)}
    (absent : ∀ word, p.text[v.pc]? = some word → hasSlot text v.pc word = false) :
    checkBlock p h text 1 v x [] = none := by
  have stop : decodeOp p text v = none := by
    unfold decodeOp
    split
    · rfl
    split
    · rfl
    rename_i word hw
    split
    · rfl
    simp [absent word hw]
  rw [checkBlock, checkTick, stop]

private theorem checkedJump {p : Svm.Program} {h : Svm.SyscallHandler Svm.InvokeCtx}
    {v : Svm.VmState} {x : Svm.InvokeCtx}
    (ver : p.version = .v3) (pc : v.pc = 0) (fetch : p.text[0]? = some 0x10255)
    (cu : v.cu = 3) (arg : v.getReg 2 = offset) :
    checkBlock p h [(0, 0x10255), (1, 0x1000000b7)] 1 v x [] =
      some (false, {v with pc := 2, cu := 2}, x) := by
  have ins : Svm.decode .v3 (Svm.RawInstr.ofWord 0x10255) =
      some (.jmp .w64 .ne 2 (.imm 0) 1) := by decide +kernel
  have present : hasSlot [(0, 0x10255), (1, 0x1000000b7)] 0 0x10255 = true := by decide +kernel
  have taken : Svm.Cond.ne.eval offset (Svm.sx32 0) = true := by decide +kernel
  have target : Svm.jumpTarget 0 1 = 2 := by decide +kernel
  rw [checkBlock, checkTick, decodeOp]
  simp only [cu, pc, fetch, ver, ins, present, extraSlot, Bool.and_self, ↓reduceIte,
    Svm.exec, Svm.Operand.sx, arg, taken, target, Svm.ExecResult.withCu] <;> rfl

/-- Any memory is allowed, including all the directly mapped regions and
the serializer's metadata. The second block starts at the cut, at PC 2. -/
theorem exported_blocks (h : Svm.SyscallHandler Svm.InvokeCtx) (m : Svm.Memory)
    (x : Svm.InvokeCtx) (extra : Codec.Call) :
    let v := loadedProgram.initState output.budget.toNat m output.initialR2
    let mid := {v with pc := 2, cu := 2}
    let last := {mid with cu := 1}
    checkBlock loadedProgram h (exportedText 0) 1 v x [] = some (false, mid, x) ∧
    checkBlock loadedProgram h (exportedText 1) 1 mid x [] = some (true, last, x) ∧
    checkBlock loadedProgram h ((0, 0x10254) :: (exportedText 0).tail) 1 v x [] = none ∧
    checkBlock loadedProgram h (exportedText 1) 1 v x [] = none ∧
    checkBlock loadedProgram h (exportedText 1) 2 mid x [] = none ∧
    checkBlock loadedProgram h (exportedText 1) 1 mid x [extra] = none := by
  obtain ⟨version, text, pc, budget, r2⟩ := loadedProgram_eq
  rw [exportedText_eq.1, exportedText_eq.2, budget, r2]
  generalize loadedProgram = p at version text pc ⊢
  rcases p with ⟨version', text', pc', off, dest, sys, vas⟩
  dsimp only at version text pc
  subst version' text' pc'
  refine ⟨?_, ?_, missingSlot ?_, missingSlot ?_, ?_, ?_⟩
  · apply checkedJump <;> rfl
  · rw [checkBlock, checkTick] <;> rfl
  · intro word fetched
    change some (0x10255 : UInt64) = some word at fetched
    cases fetched
    change hasSlot [(0, 0x10254), (1, 0x1000000b7)] 0 0x10255 = false
    decide +kernel
  · intro word _
    change hasSlot [(2, 0x95)] 0 word = false
    simp [hasSlot]
  · rw [checkBlock, checkTick] <;> rfl
  · rw [checkBlock, checkTick] <;> rfl

theorem exported_checked_run (h : Svm.SyscallHandler Svm.InvokeCtx) (m : Svm.Memory)
    (x : Svm.InvokeCtx) :
    let v := loadedProgram.initState output.budget.toNat m output.initialR2
    Svm.run loadedProgram h v x = .exit {v with pc := 2, cu := 1} x := by
  obtain ⟨first, last, _⟩ := exported_blocks h m x default
  have start := (checkBlock_sound first).1.run _ (Nat.le_refl _)
  have stop := (checkBlock_sound last).1.run _ (Nat.le_refl _)
  exact start.trans stop

#assert_std_axioms exportedText_eq loadedProgram_eq exported_blocks exported_checked_run
end SolanaLift.Cfg.Branch.Example
