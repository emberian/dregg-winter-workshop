-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.CompileSoundAux

/-!
# Single-Step & Control-Flow Glue Lemmas (`Dreggference.Evm.CompileSoundSteps`)

Symbolic stepping lemmas over `CodeAt` for compiler-emitted control-flow glue (`STOP`, `JUMPDEST`,
`ISZERO`, `PUSH2`, `JUMP`, `JUMPI`, branch entry traps, join jumps, loop back-edges, and
subroutine `callFn` prologues).
-/

namespace Dreggference.Evm

set_option autoImplicit false

theorem evmStep_at_stop {subExec : Option SubCallFn} {code : ByteArray} {jd : Array Bool}
    {pc : Nat} {rest : List UInt8} (hAt : CodeAt code jd pc (0x00 :: rest))
    (env : CallEnv) (w : WorldState) (cs : CoreState) :
    evmRun subExec code jd env w { pc := pc, core := cs } =
      .returnOut w ByteArray.empty cs.gas := by
  apply evmRun_halt
  unfold evmStep; dsimp only
  rw [hAt.readHead]
  rfl

theorem evmStep_at_jumpdest {subExec : Option SubCallFn} {code : ByteArray} {jd : Array Bool}
    {pc : Nat} {rest : List UInt8} (hAt : CodeAt code jd pc (0x5b :: rest))
    (env : CallEnv) (w : WorldState) (cs : CoreState) :
    evmRun subExec code jd env w { pc := pc, core := cs } =
      if 1 ≤ cs.gas then
        evmRun subExec code jd env w { pc := pc + 1, core := { cs with gas := cs.gas - 1 } }
      else
        .trap := by
  by_cases hG : 1 ≤ cs.gas
  · simp only [hG, ↓reduceIte]
    apply evmRun_cont
    unfold evmStep; dsimp only
    rw [hAt.readHead]
    have hNotPush : (0x60 ≤ (0x5b : UInt8) && (0x5b : UInt8) ≤ 0x7f) = false := rfl
    simp only [hNotPush, Bool.false_eq_true, ↓reduceIte]
    simp [hG]
  · simp only [hG, ↓reduceIte]
    apply evmRun_halt
    unfold evmStep; dsimp only
    rw [hAt.readHead]
    have hNotPush : (0x60 ≤ (0x5b : UInt8) && (0x5b : UInt8) ≤ 0x7f) = false := rfl
    simp only [hNotPush, Bool.false_eq_true, ↓reduceIte]
    simp [hG]

theorem evmStep_at_iszero {subExec : Option SubCallFn} {code : ByteArray} {jd : Array Bool}
    {pc : Nat} {rest : List UInt8} (hAt : CodeAt code jd pc (0x15 :: rest))
    (env : CallEnv) (w : WorldState) (cond : Word) (stk : List Word)
    (mem : ByteArray) (aw gas : Nat) (rd : ByteArray) :
    evmRun subExec code jd env w
        { pc := pc, core := { stack := cond :: stk, mem := mem, activeWords := aw, gas := gas, returndata := rd } } =
      if 3 ≤ gas then
        evmRun subExec code jd env w
          { pc := pc + 1, core := { stack := boolWord (cond == 0#256) :: stk, mem := mem, activeWords := aw, gas := gas - 3, returndata := rd } }
      else
        .trap := by
  have hFlags := isAllowedCoreOp_not_push_or_ctrl (op := 0x15) rfl
  by_cases hG : 3 ≤ gas
  · simp only [hG, ↓reduceIte]
    apply evmRun_cont
    unfold evmStep; dsimp only
    rw [hAt.readHead]
    rcases hFlags with ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11⟩
    simp only [f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, Bool.false_eq_true, ↓reduceIte]
    unfold execCoreOpcode unPureOp
    have hD : (0x80 ≤ (0x15 : UInt8) && (0x15 : UInt8) ≤ 0x8f) = false := rfl
    have hS : (0x90 ≤ (0x15 : UInt8) && (0x15 : UInt8) ≤ 0x9f) = false := rfl
    have hL : (0xa0 ≤ (0x15 : UInt8) && (0x15 : UInt8) ≤ 0xa4) = false := rfl
    simp only [hD, hS, hL, Bool.false_eq_true, ↓reduceIte]
    simp [hG]
  · simp only [hG, ↓reduceIte]
    apply evmRun_halt
    unfold evmStep; dsimp only
    rw [hAt.readHead]
    rcases hFlags with ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11⟩
    simp only [f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, Bool.false_eq_true, ↓reduceIte]
    unfold execCoreOpcode unPureOp
    have hD : (0x80 ≤ (0x15 : UInt8) && (0x15 : UInt8) ≤ 0x8f) = false := rfl
    have hS : (0x90 ≤ (0x15 : UInt8) && (0x15 : UInt8) ≤ 0x9f) = false := rfl
    have hL : (0xa0 ≤ (0x15 : UInt8) && (0x15 : UInt8) ≤ 0xa4) = false := rfl
    simp only [hD, hS, hL, Bool.false_eq_true, ↓reduceIte]
    simp [hG]

theorem evmStep_at_push2 {subExec : Option SubCallFn} {code : ByteArray} {jd : Array Bool}
    {pc target : Nat} {rest : List UInt8}
    (hAt : CodeAt code jd pc (encodePush2 target ++ rest))
    (hLt : target < 65536)
    (env : CallEnv) (w : WorldState) (cs : CoreState) :
    evmRun subExec code jd env w { pc := pc, core := cs } =
      if 3 ≤ cs.gas && cs.stack.length < maxStackDepth then
        evmRun subExec code jd env w
          { pc := pc + 3, core := { cs with stack := BitVec.ofNat 256 target :: cs.stack, gas := cs.gas - 3 } }
      else
        .trap := by
  have hAt' : CodeAt code jd pc (0x61 :: ([UInt8.ofNat ((target / 256) % 256), UInt8.ofNat (target % 256)] ++ rest)) := hAt
  have hHead : readByteZeroPad code pc = 0x61 := hAt'.readHead
  have hSlice : readSliceZeroPad code (pc + 1) 2 =
      [UInt8.ofNat ((target / 256) % 256), UInt8.ofNat (target % 256)] := hAt'.readSliceAfterHead
  have hPush : (0x60 ≤ (0x61 : UInt8) && (0x61 : UInt8) ≤ 0x7f) = true := rfl
  have hLen : ((0x61 : UInt8) - 0x5f).toNat = 2 := rfl
  have hImm := encodePush2_decode_word hLt
  by_cases hOk : (3 ≤ cs.gas && cs.stack.length < maxStackDepth) = true
  · simp only [hOk, ↓reduceIte]
    apply evmRun_cont
    unfold evmStep; dsimp only
    rw [hHead]
    simp only [hPush, ↓reduceIte, hLen, hSlice, hImm]
    unfold pushWordCap
    simp only [hOk, ↓reduceIte]
  · simp only [hOk, Bool.false_eq_true, ↓reduceIte]
    apply evmRun_halt
    unfold evmStep; dsimp only
    rw [hHead]
    simp only [hPush, ↓reduceIte, hLen, hSlice, hImm]
    unfold pushWordCap
    simp only [hOk, Bool.false_eq_true, ↓reduceIte]

theorem evmStep_at_jump {subExec : Option SubCallFn} {code : ByteArray} {jd : Array Bool}
    {pc target : Nat} {rest : List UInt8}
    (hAt : CodeAt code jd pc (0x56 :: rest))
    (hJd : isValidJumpDest jd target = true)
    (hLt : target < 65536)
    (env : CallEnv) (w : WorldState) (stk : List Word)
    (mem : ByteArray) (aw gas : Nat) (rd : ByteArray) :
    evmRun subExec code jd env w
        { pc := pc, core := { stack := BitVec.ofNat 256 target :: stk, mem := mem, activeWords := aw, gas := gas, returndata := rd } } =
      if 8 ≤ gas then
        evmRun subExec code jd env w
          { pc := target, core := { stack := stk, mem := mem, activeWords := aw, gas := gas - 8, returndata := rd } }
      else
        .trap := by
  have hHead := hAt.readHead
  have hNotPush : (0x60 ≤ (0x56 : UInt8) && (0x56 : UInt8) ≤ 0x7f) = false := rfl
  have hDestNat := encodePush2_word_toNat hLt
  by_cases hG : 8 ≤ gas
  · simp only [hG, ↓reduceIte]
    apply evmRun_cont
    unfold evmStep; dsimp only
    rw [hHead]
    simp only [hNotPush, Bool.false_eq_true, ↓reduceIte]
    simp [hDestNat, hJd, hG]
  · simp only [hG, ↓reduceIte]
    apply evmRun_halt
    unfold evmStep; dsimp only
    rw [hHead]
    simp only [hNotPush, Bool.false_eq_true, ↓reduceIte]
    simp [hDestNat, hJd, hG]

theorem evmStep_at_jumpi {subExec : Option SubCallFn} {code : ByteArray} {jd : Array Bool}
    {pc target : Nat} {rest : List UInt8}
    (hAt : CodeAt code jd pc (0x57 :: rest))
    (hJd : isValidJumpDest jd target = true)
    (hLt : target < 65536)
    (env : CallEnv) (w : WorldState) (cond : Word) (stk : List Word)
    (mem : ByteArray) (aw gas : Nat) (rd : ByteArray) :
    evmRun subExec code jd env w
        { pc := pc, core := { stack := BitVec.ofNat 256 target :: cond :: stk, mem := mem, activeWords := aw, gas := gas, returndata := rd } } =
      if 10 ≤ gas then
        evmRun subExec code jd env w
          { pc := if cond != 0#256 then target else pc + 1,
            core := { stack := stk, mem := mem, activeWords := aw, gas := gas - 10, returndata := rd } }
      else
        .trap := by
  have hHead := hAt.readHead
  have hNotPush : (0x60 ≤ (0x57 : UInt8) && (0x57 : UInt8) ≤ 0x7f) = false := rfl
  have hDestNat := encodePush2_word_toNat hLt
  by_cases hG : 10 ≤ gas
  · simp only [hG, ↓reduceIte]
    apply evmRun_cont
    unfold evmStep; dsimp only
    rw [hHead]
    simp only [hNotPush, Bool.false_eq_true, ↓reduceIte]
    by_cases hNz : (cond != 0#256) = true <;> simp [hDestNat, hJd, hG, hNz]
  · simp only [hG, ↓reduceIte]
    apply evmRun_halt
    unfold evmStep; dsimp only
    rw [hHead]
    simp only [hNotPush, Bool.false_eq_true, ↓reduceIte]
    simp [hG]

def FnsAt (code : ByteArray) (jd : Array Bool) (fnOffsets : Array Nat)
    (fns : Array EvmFn) (bound : Nat) : Prop :=
  ∀ j, j < bound →
    ∃ fn, fns[j]? = some fn ∧
      checkFnValid j fn = .ok () ∧
      Nonempty (CodeAt code jd (fnOffsets.getD j 0)
        ([0x5b] ++ emitStmt fnOffsets fn.body (fnOffsets.getD j 0 + 1) ++ [0x56]))

theorem FnsAt.mono {code : ByteArray} {jd : Array Bool} {fnOffsets : Array Nat}
    {fns : Array EvmFn} {b1 b2 : Nat} (h : FnsAt code jd fnOffsets fns b2) (hLe : b1 ≤ b2) :
    FnsAt code jd fnOffsets fns b1 :=
  fun j hj => h j (Nat.lt_of_lt_of_le hj hLe)

theorem if_entry_trap_equiv {subExec : Option SubCallFn} {code : ByteArray} {jd : Array Bool}
    {basePc elsePc : Nat} {restCode1 restCode2 restCode3 : List UInt8}
    (h15 : CodeAt code jd basePc (0x15 :: restCode1))
    (hPush : CodeAt code jd (basePc + 1) (encodePush2 elsePc ++ restCode2))
    (hJumpi : CodeAt code jd (basePc + 4) (0x57 :: restCode3))
    (hElseJd : isValidJumpDest jd elsePc = true)
    (hElseLt : elsePc < 65536)
    (env : CallEnv) (w : WorldState) (cond : Word) (rest below : List Word)
    (mem : ByteArray) (aw gas : Nat) (rd : ByteArray)
    (hTrap : (gas < 16 || !(1 + rest.length + below.length < maxStackDepth)) = true) :
    evmRun subExec code jd env w
      { pc := basePc, core := { stack := cond :: (rest ++ below), mem := mem, activeWords := aw, gas := gas, returndata := rd } } =
      .trap := by
  rw [evmStep_at_iszero h15]
  by_cases hG3 : 3 ≤ gas
  · simp only [hG3, ↓reduceIte]
    rw [evmStep_at_push2 hPush hElseLt]
    dsimp only
    have hLen : (boolWord (cond == 0#256) :: (rest ++ below)).length = 1 + rest.length + below.length := by
      simp; omega
    rw [hLen]
    by_cases hOk2 : (3 ≤ gas - 3 && 1 + rest.length + below.length < maxStackDepth) = true
    · simp only [hOk2, ↓reduceIte]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hOk2
      have hG16 : gas < 16 := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at hTrap
        rcases hTrap with h1 | h2
        · exact h1
        · exact absurd hOk2.2 h2
      rw [evmStep_at_jumpi hJumpi hElseJd hElseLt]
      have hNot10 : ¬ (10 ≤ gas - 3 - 3) := by omega
      simp [hNot10]
    · simp [hOk2]
  · simp [hG3]

theorem jump_to_jd_step {subExec : Option SubCallFn} {code : ByteArray} {jd : Array Bool}
    {pc target : Nat} {r1 r2 r3 : List UInt8}
    (hPush : CodeAt code jd pc (encodePush2 target ++ r1))
    (hJump : CodeAt code jd (pc + 3) (0x56 :: r2))
    (hDest : CodeAt code jd target (0x5b :: r3))
    (env : CallEnv) (w : WorldState) (cs : CoreState) (below : List Word) :
    evmRun subExec code jd env w { pc := pc, core := { cs with stack := cs.stack ++ below } } =
      if cs.gas < 12 || !(cs.stack.length + below.length < maxStackDepth) then
        .trap
      else
        evmRun subExec code jd env w
          { pc := target + 1, core := { cs with stack := cs.stack ++ below, gas := cs.gas - 12 } } := by
  have hLt := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hDest.offset_lt_65536
  rcases cs with ⟨stk, mem, aw, gas, rd⟩
  dsimp only
  have hJd := hDest.isJumpDest
  rw [evmStep_at_push2 hPush hLt]
  dsimp only
  rw [List.length_append]
  by_cases hTrap : (gas < 12 || !(stk.length + below.length < maxStackDepth)) = true
  · simp only [hTrap, ↓reduceIte]
    by_cases hOk1 : (3 ≤ gas && stk.length + below.length < maxStackDepth) = true
    · simp only [hOk1, ↓reduceIte]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hOk1
      have hG12 : gas < 12 := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at hTrap
        rcases hTrap with h1 | h2
        · exact h1
        · exact absurd hOk1.2 h2
      rw [evmStep_at_jump hJump hJd hLt]
      by_cases hG8 : 8 ≤ gas - 3
      · simp only [hG8, ↓reduceIte]
        rw [evmStep_at_jumpdest hDest]
        dsimp only
        have hNot1 : ¬ (1 ≤ gas - 3 - 8) := by omega
        simp [hNot1]
      · simp [hG8]
    · simp [hOk1]
  · simp only [hTrap, Bool.false_eq_true, ↓reduceIte]
    have hGe12 : 12 ≤ gas ∧ stk.length + below.length < maxStackDepth := by
      revert hTrap
      by_cases h1 : gas < 12 <;> by_cases h2 : stk.length + below.length < maxStackDepth <;> simp [h1, h2] <;> omega
    have hOk1 : (3 ≤ gas && stk.length + below.length < maxStackDepth) = true := by
      simp [hGe12.2]; omega
    simp only [hOk1, ↓reduceIte]
    rw [evmStep_at_jump hJump hJd hLt]
    have hG8 : 8 ≤ gas - 3 := by omega
    simp only [hG8, ↓reduceIte]
    rw [evmStep_at_jumpdest hDest]
    dsimp only
    have hG1 : 1 ≤ gas - 3 - 8 := by omega
    have hSub : gas - 3 - 8 - 1 = gas - 12 := by omega
    simp only [hG1, ↓reduceIte, hSub]

theorem back_jump_step {subExec : Option SubCallFn} {code : ByteArray} {jd : Array Bool}
    {pc target : Nat} {r1 r2 r3 : List UInt8}
    (hPush : CodeAt code jd pc (encodePush2 target ++ r1))
    (hJump : CodeAt code jd (pc + 3) (0x56 :: r2))
    (hDest : CodeAt code jd target (0x5b :: r3))
    (env : CallEnv) (w : WorldState) (cs : CoreState) (below : List Word) :
    evmRun subExec code jd env w { pc := pc, core := { cs with stack := cs.stack ++ below } } =
      if cs.gas < 11 || !(cs.stack.length + below.length < maxStackDepth) then
        .trap
      else
        evmRun subExec code jd env w
          { pc := target, core := { cs with stack := cs.stack ++ below, gas := cs.gas - 11 } } := by
  have hLt := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hDest.offset_lt_65536
  rcases cs with ⟨stk, mem, aw, gas, rd⟩
  dsimp only
  have hJd := hDest.isJumpDest
  rw [evmStep_at_push2 hPush hLt]
  dsimp only
  rw [List.length_append]
  by_cases hTrap : (gas < 11 || !(stk.length + below.length < maxStackDepth)) = true
  · simp only [hTrap, ↓reduceIte]
    by_cases hOk1 : (3 ≤ gas && stk.length + below.length < maxStackDepth) = true
    · simp only [hOk1, ↓reduceIte]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hOk1
      have hG11 : gas < 11 := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at hTrap
        rcases hTrap with h1 | h2
        · exact h1
        · exact absurd hOk1.2 h2
      rw [evmStep_at_jump hJump hJd hLt]
      have hNot8 : ¬ (8 ≤ gas - 3) := by omega
      simp [hNot8]
    · simp [hOk1]
  · simp only [hTrap, Bool.false_eq_true, ↓reduceIte]
    have hGe11 : 11 ≤ gas ∧ stk.length + below.length < maxStackDepth := by
      revert hTrap
      by_cases h1 : gas < 11 <;> by_cases h2 : stk.length + below.length < maxStackDepth <;> simp [h1, h2] <;> omega
    have hOk1 : (3 ≤ gas && stk.length + below.length < maxStackDepth) = true := by
      simp [hGe11.2]; omega
    simp only [hOk1, ↓reduceIte]
    rw [evmStep_at_jump hJump hJd hLt]
    have hG8 : 8 ≤ gas - 3 := by omega
    have hSub : gas - 3 - 8 = gas - 11 := by omega
    simp only [hG8, ↓reduceIte, hSub]

theorem call_entry_step {subExec : Option SubCallFn} {code : ByteArray} {jd : Array Bool}
    {basePc fnPc : Nat} {r1 r2 r3 rFn : List UInt8}
    (hPushRet : CodeAt code jd basePc (encodePush2 (basePc + 7) ++ r1))
    (hPushFn  : CodeAt code jd (basePc + 3) (encodePush2 fnPc ++ r2))
    (hJump    : CodeAt code jd (basePc + 6) (0x56 :: r3))
    (hRetDest : CodeAt code jd (basePc + 7) (0x5b :: []))
    (hFnDest  : CodeAt code jd fnPc (0x5b :: rFn))
    (env : CallEnv) (w : WorldState) (cs : CoreState) (below : List Word) :
    evmRun subExec code jd env w { pc := basePc, core := { cs with stack := cs.stack ++ below } } =
      if cs.gas < 15 || !(cs.stack.length + below.length + 1 < maxStackDepth) then
        .trap
      else
        evmRun subExec code jd env w
          { pc := fnPc + 1,
            core := { cs with stack := BitVec.ofNat 256 (basePc + 7) :: (cs.stack ++ below), gas := cs.gas - 15 } } := by
  have hRetLt := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hRetDest.offset_lt_65536
  have hFnLt  := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hFnDest.offset_lt_65536
  have hFnJd  := hFnDest.isJumpDest
  rcases cs with ⟨stk, mem, aw, gas, rd⟩
  dsimp only
  rw [evmStep_at_push2 hPushRet hRetLt]
  dsimp only
  rw [List.length_append]
  by_cases hTrap : (gas < 15 || !(stk.length + below.length + 1 < maxStackDepth)) = true
  · simp only [hTrap, ↓reduceIte]
    by_cases hOk1 : (3 ≤ gas && stk.length + below.length < maxStackDepth) = true
    · simp only [hOk1, ↓reduceIte]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hOk1
      rw [evmStep_at_push2 hPushFn hFnLt]
      dsimp only
      have hLen2 : (BitVec.ofNat 256 (basePc + 7) :: (stk ++ below)).length = stk.length + below.length + 1 := by
        simp
      rw [hLen2]
      by_cases hOk2 : (3 ≤ gas - 3 && stk.length + below.length + 1 < maxStackDepth) = true
      · simp only [hOk2, ↓reduceIte]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hOk2
        have hG15 : gas < 15 := by
          simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at hTrap
          rcases hTrap with h1 | h2
          · exact h1
          · exact absurd hOk2.2 h2
        rw [evmStep_at_jump hJump hFnJd hFnLt]
        by_cases hG8 : 8 ≤ gas - 3 - 3
        · simp only [hG8, ↓reduceIte]
          rw [evmStep_at_jumpdest hFnDest]
          dsimp only
          have hNot1 : ¬ (1 ≤ gas - 3 - 3 - 8) := by omega
          simp [hNot1]
        · simp [hG8]
      · simp [hOk2]
    · simp [hOk1]
  · simp only [hTrap, Bool.false_eq_true, ↓reduceIte]
    have hGe15 : 15 ≤ gas ∧ stk.length + below.length + 1 < maxStackDepth := by
      revert hTrap
      by_cases h1 : gas < 15 <;> by_cases h2 : stk.length + below.length + 1 < maxStackDepth <;> simp [h1, h2] <;> omega
    have hOk1 : (3 ≤ gas && stk.length + below.length < maxStackDepth) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    simp only [hOk1, ↓reduceIte]
    rw [evmStep_at_push2 hPushFn hFnLt]
    dsimp only
    have hLen2 : (BitVec.ofNat 256 (basePc + 7) :: (stk ++ below)).length = stk.length + below.length + 1 := by
      simp
    rw [hLen2]
    have hOk2 : (3 ≤ gas - 3 && stk.length + below.length + 1 < maxStackDepth) = true := by
      simp [hGe15.2]; omega
    simp only [hOk2, ↓reduceIte]
    rw [evmStep_at_jump hJump hFnJd hFnLt]
    have hG8 : 8 ≤ gas - 3 - 3 := by omega
    simp only [hG8, ↓reduceIte]
    rw [evmStep_at_jumpdest hFnDest]
    dsimp only
    have hG1 : 1 ≤ gas - 3 - 3 - 8 := by omega
    have hSub : gas - 3 - 3 - 8 - 1 = gas - 15 := by omega
    simp only [hG1, ↓reduceIte, hSub]

theorem checkFnsAux_get {fns : Array EvmFn} :
    ∀ (k : Nat), checkFnsAux fns k = .ok () →
      ∀ j fn, j < k → fns[j]? = some fn → checkFnValid j fn = .ok ()
  | 0, _, _, _, hj, _ => absurd hj (Nat.not_lt_zero _)
  | k + 1, hOk, j, fn, hj, hGet => by
    unfold checkFnsAux at hOk
    cases hk : checkFnsAux fns k with
    | error _ => rw [hk] at hOk; cases hOk
    | ok u =>
      cases u
      rw [hk] at hOk; dsimp only [Bind.bind, Except.bind] at hOk
      by_cases hEq : j = k
      · subst hEq; rw [hGet] at hOk; exact hOk
      · exact checkFnsAux_get k hk j fn (by omega) hGet

def fnOffsetsList : Nat → List EvmFn → List Nat
  | _, [] => []
  | pc, fn :: rest => pc :: fnOffsetsList (pc + fnByteSize fn) rest

theorem computeFnOffsets_toList (startPc : Nat) (fns : Array EvmFn) :
    (computeFnOffsets startPc fns).toList = fnOffsetsList startPc fns.toList := by
  unfold computeFnOffsets
  rw [← Array.foldl_toList]
  have hGen : ∀ (xs : List EvmFn) (acc : Array Nat) (pc : Nat),
      (xs.foldl (fun (a, cur) fn => (a.push cur, cur + fnByteSize fn)) (acc, pc)).1.toList =
        acc.toList ++ fnOffsetsList pc xs := by
    intro xs
    induction xs with
    | nil => intros; simp [fnOffsetsList]
    | cons fn rest ih =>
      intro acc pc
      simp only [List.foldl_cons, fnOffsetsList, ih (acc.push pc) (pc + fnByteSize fn),
        Array.toList_push, List.append_assoc, List.singleton_append]
  simpa using hGen fns.toList #[] startPc

theorem fnsAt_from_list {code : ByteArray} {jd : Array Bool} {fnOffsets : Array Nat}
    (hJd : jd = scanJumpDests code) (hCap : code.size ≤ maxCodeSize) :
    ∀ (xs : List EvmFn) (leftFns : List EvmFn) (leftOffs : List Nat) (pre : List UInt8),
      fnOffsets.toList = leftOffs ++ fnOffsetsList pre.length xs →
      leftOffs.length = leftFns.length →
      code.data.toList = pre ++ emitFnsFrom fnOffsets xs pre.length →
      wfCode pre = true →
      (∀ i fn, xs[i]? = some fn → checkFnValid (leftFns.length + i) fn = .ok ()) →
      ∀ i fn, xs[i]? = some fn →
        Nonempty (CodeAt code jd (fnOffsets.getD (leftFns.length + i) 0)
          ([0x5b] ++ emitStmt fnOffsets fn.body (fnOffsets.getD (leftFns.length + i) 0 + 1) ++ [0x56]))
  | [], _, _, _, _, _, _, _, _, _, _, hGet => by simp at hGet
  | fn :: rest, leftFns, leftOffs, pre, hOffEq, hLeftLen, hCodeEq, hWfPre, hAllValid, i, fnTarget, hGet => by
    have hFnValid0 : checkFnValid leftFns.length fn = .ok () := by
      simpa using hAllValid 0 fn rfl
    have hWfFrag : wfCode ([0x5b] ++ emitStmt fnOffsets fn.body (pre.length + 1) ++ [0x56]) = true := by
      unfold checkFnValid at hFnValid0
      cases hb : checkStmtStack leftFns.length fn.body 0 with
      | error _ => rw [hb] at hFnValid0; cases hFnValid0
      | ok out =>
        simp only [List.append_assoc]
        exact wfCode_append rfl (wfCode_append (emitStmt_wfCode fnOffsets fn.body 0 out hb _) rfl)
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hGet
      subst hGet
      have hOffAt : fnOffsets.getD leftFns.length 0 = pre.length := by
        rw [Array.getD_eq_getD_getElem?]
        have hArr : fnOffsets[leftFns.length]? = fnOffsets.toList[leftFns.length]? := by
          by_cases h : leftFns.length < fnOffsets.size <;> simp [h]
        rw [hArr, hOffEq, ← hLeftLen, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
        rfl
      rw [Nat.add_zero, hOffAt]
      exact ⟨{
        pre := pre
        suf := emitFnsFrom fnOffsets rest (pre.length + fnByteSize fn)
        eqBytes := by rw [hCodeEq]; simp [emitFnsFrom, List.append_assoc]
        preLen := rfl
        wfPre := hWfPre
        wfFrag := hWfFrag
        eqJd := hJd
        sizeCap := hCap
      }⟩
    | succ i' =>
      simp only [List.getElem?_cons_succ] at hGet
      let frag := [0x5b] ++ emitStmt fnOffsets fn.body (pre.length + 1) ++ [0x56]
      have hFragLen : frag.length = fnByteSize fn := by
        simp [frag, fnByteSize, emitStmt_length]; omega
      let pre' := pre ++ frag
      have hPre'Len : pre'.length = pre.length + fnByteSize fn := by
        simp [pre', hFragLen]
      have hRec := fnsAt_from_list (code := code) (jd := jd) (fnOffsets := fnOffsets)
        hJd hCap rest (leftFns ++ [fn]) (leftOffs ++ [pre.length]) pre'
        (by rw [hPre'Len, hOffEq]; simp [fnOffsetsList, List.append_assoc])
        (by simp [hLeftLen])
        (by rw [hPre'Len, hCodeEq]; simp [pre', frag, emitFnsFrom, List.append_assoc])
        (wfCode_append hWfPre hWfFrag)
        (fun k f hk => by
          have hk' := hAllValid (k + 1) f (by simpa using hk)
          have hIdx : (leftFns ++ [fn]).length + k = leftFns.length + (k + 1) := by simp; omega
          rwa [hIdx])
        i' fnTarget hGet
      have hIdxEq : (leftFns ++ [fn]).length + i' = leftFns.length + (i' + 1) := by simp; omega
      rwa [hIdxEq] at hRec

end Dreggference.Evm
