-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.CompileSoundSteps

/-!
# Master Verified Structured EVM Compiler Soundness (`Dreggference.Evm.CompileSound`)

Proves the exact-gas, zero-FFI, zero-`native_decide`, zero-Mathlib bytecode compiler equivalence
theorem (`#assert_std_axioms`):

```lean
theorem evmCompile_sound (prog : EvmProg) (code : ByteArray)
    (hComp : EvmProg.compile prog = .ok code)
    (env : CallEnv) (w : WorldState) (gas : Nat) :
    evmExecFrame code env w gas = EvmProg.eval prog env w gas
```

Together with multi-depth `evmCompile_sound_depth` and a kernel-evaluated non-vacuity tooth
(`tooth_evmCompile_sound_nonvacuous`) executing a compiled `ifNz` + `whileNz` + `callFn` +
Cancun EIP-1153 `TSTORE`/`TLOAD` + `KECCAK256` contract program inside Lean's logical kernel!
-/

namespace Dreggference.Evm

set_option autoImplicit false

/-! ## 1. Main Compositional Statement Simulation (`emitStmt_correct`) -/

private theorem boolWord_eq_zero_ne_zero (cond : Word) :
    (boolWord (cond == 0#256) != 0#256) = (cond == 0#256) := by
  unfold boolWord
  cases cond == 0#256 <;> rfl

theorem emitStmt_correct (subExec : Option SubCallFn) (code : ByteArray) (jd : Array Bool)
    (fnOffsets : Array Nat) (fns : Array EvmFn) (env : CallEnv) :
    ∀ (rank : Nat),
      FnsAt code jd fnOffsets fns rank →
      ∀ (s : EvmStmt) (basePc : Nat) (outOpt : Option Nat) (w : WorldState)
        (cs : CoreState) (below : List Word),
        CodeAt code jd basePc (emitStmt fnOffsets s basePc) →
        checkStmtStack rank s cs.stack.length = .ok outOpt →
        below.length ≤ maxStackDepth →
        match evalStmt subExec fns env rank s below.length w cs with
        | .halt res =>
            evmRun subExec code jd env w
              { pc := basePc, core := { cs with stack := cs.stack ++ below } } = res
        | .cont w' cs' =>
            outOpt = some cs'.stack.length ∧
            evmRun subExec code jd env w
              { pc := basePc, core := { cs with stack := cs.stack ++ below } } =
            evmRun subExec code jd env w'
              { pc := basePc + stmtByteSize s, core := { cs' with stack := cs'.stack ++ below } } := by
  intro rank
  induction rank using Nat.strongRecOn with
  | ind rank ihRank =>
    intro hFns s
    induction s with
    | skip =>
      intro basePc outOpt w cs below _ hChk _
      dsimp only [checkStmtStack] at hChk
      injection hChk with hOut
      unfold evalStmt stmtByteSize
      simp [hOut.symm]
    | prim p =>
      intro basePc outOpt w cs below hAt hChk hBelow
      dsimp only [checkStmtStack] at hChk
      cases hpStep : primOpStepStack p cs.stack.length with
      | error _ => rw [hpStep] at hChk; cases hChk
      | ok hNext =>
        rw [hpStep] at hChk; dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at hChk
        injection hChk with hOut; subst hOut
        unfold evalStmt evalPrimOp
        cases p with
        | coreOp op =>
          dsimp only [primOpStepStack] at hpStep
          cases hSpec : coreOpStackSpec op with
          | none => rw [hSpec] at hpStep; cases hpStep
          | some spec =>
            rcases spec with ⟨pops, pushes, reqDepth⟩
            rw [hSpec] at hpStep; dsimp only at hpStep
            by_cases hBad : (cs.stack.length < reqDepth || cs.stack.length < pops) = true
            · simp [hBad] at hpStep
            have hBounds : reqDepth ≤ cs.stack.length ∧ pops ≤ cs.stack.length := by
              revert hBad
              by_cases h1 : cs.stack.length < reqDepth <;> by_cases h2 : cs.stack.length < pops <;> simp [h1, h2] <;> omega
            simp only [hBad, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hpStep
            subst hpStep
            have hAllow : isAllowedCoreOp op = true := by unfold isAllowedCoreOp; simp [hSpec]
            have hFlags := isAllowedCoreOp_not_push_or_ctrl hAllow
            rcases hFlags with ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11⟩
            have hHead : readByteZeroPad code basePc = op := hAt.readHead
            have ⟨hAppEq, hAppLen⟩ := execCoreOpcode_append_stack (subExec := subExec) hSpec
              (env := env) (w := w) hBounds.1 hBounds.2 hBelow
            simp only [hAllow, ↓reduceIte]
            cases hc : execCoreOpcode subExec (maxStackDepth - below.length) op env w cs with
            | none =>
              dsimp only
              apply evmRun_halt
              unfold evmStep; dsimp only
              rw [hHead]
              simp only [f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, Bool.false_eq_true, ↓reduceIte]
              rw [hAppEq, hc]; rfl
            | some pair =>
              rcases pair with ⟨w', cs'⟩
              dsimp only
              refine ⟨congrArg some (hAppLen w' cs' hc).symm, ?_⟩
              apply evmRun_cont
              unfold evmStep; dsimp only
              rw [hHead]
              simp only [f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, Bool.false_eq_true, ↓reduceIte]
              rw [hAppEq, hc]; rfl
        | pushBytes bs =>
          dsimp only [primOpStepStack] at hpStep
          by_cases hLen : (1 ≤ bs.length && bs.length ≤ 32) = true
          · simp only [hLen, ↓reduceIte, Except.ok.injEq] at hpStep ⊢
            subst hpStep
            have hLenPair : 1 ≤ bs.length ∧ bs.length ≤ 32 := by
              simpa [Bool.and_eq_true] using hLen
            obtain ⟨hRange, hSub⟩ := pushOpcode_range_and_len hLenPair.1 hLenPair.2
            have hAt' : CodeAt code jd basePc (UInt8.ofNat (0x5f + bs.length) :: (bs ++ [])) := by
              simpa [emitStmt, encodePrimOp] using hAt
            have hHead := hAt'.readHead
            have hSlice := hAt'.readSliceAfterHead
            have hPushApp := pushWordCap_append_stack (v := bytesToWordBE bs) (cost := 3) (cs := cs) hBelow
            cases hp : pushWordCap (maxStackDepth - below.length) (bytesToWordBE bs) 3 cs with
            | none =>
              dsimp only
              apply evmRun_halt
              unfold evmStep; dsimp only
              rw [hHead]
              simp only [hRange, ↓reduceIte, hSub, hSlice, hPushApp, hp, Option.map_none]
            | some cs' =>
              dsimp only
              have hCsLen : cs'.stack.length = cs.stack.length + 1 := by
                unfold pushWordCap at hp
                by_cases hOk : (3 ≤ cs.gas && cs.stack.length < maxStackDepth - below.length) = true
                · simp only [hOk, ↓reduceIte, Option.some.injEq] at hp; subst hp; simp
                · simp [hOk] at hp
              refine ⟨congrArg some hCsLen.symm, ?_⟩
              have hSz : stmtByteSize (.prim (.pushBytes bs)) = 1 + bs.length := by
                simp [stmtByteSize, encodePrimOp]; omega
              rw [hSz, ← Nat.add_assoc]
              apply evmRun_cont
              unfold evmStep; dsimp only
              rw [hHead]
              simp only [hRange, ↓reduceIte, hSub, hSlice, hPushApp, hp, Option.map_some]
          · simp [hLen] at hpStep
    | halt hop =>
      intro basePc outOpt w cs below hAt hChk _
      dsimp only [checkStmtStack] at hChk
      cases hh : haltOpCheckStack hop cs.stack.length with
      | error _ => rw [hh] at hChk; cases hChk
      | ok _ =>
        unfold evalStmt evalHaltOp
        dsimp only
        cases hop with
        | stop =>
          exact evmStep_at_stop hAt env w { cs with stack := cs.stack ++ below }
        | invalid =>
          apply evmRun_halt
          unfold evmStep; dsimp only
          have hHead : readByteZeroPad code basePc = 0xfe := hAt.readHead
          rw [hHead]; rfl
        | returnOp =>
          dsimp only [haltOpCheckStack] at hh
          rcases cs with ⟨_ | ⟨offW, _ | ⟨szW, r⟩⟩, mem, aw, gas, rd⟩
          · simp at hh
          · simp at hh
          · dsimp only [List.cons_append]
            apply evmRun_halt
            unfold evmStep; dsimp only
            have hHead : readByteZeroPad code basePc = 0xf3 := hAt.readHead
            rw [hHead]
            have hNotPush : (0x60 ≤ (0xf3 : UInt8) && (0xf3 : UInt8) ≤ 0x7f) = false := rfl
            simp only [hNotPush, Bool.false_eq_true, ↓reduceIte]
            by_cases hG : (expandMem1 aw offW.toNat szW.toNat).2 ≤ gas <;> simp [hG]
        | revertOp =>
          dsimp only [haltOpCheckStack] at hh
          rcases cs with ⟨_ | ⟨offW, _ | ⟨szW, r⟩⟩, mem, aw, gas, rd⟩
          · simp at hh
          · simp at hh
          · dsimp only [List.cons_append]
            apply evmRun_halt
            unfold evmStep; dsimp only
            have hHead : readByteZeroPad code basePc = 0xfd := hAt.readHead
            rw [hHead]
            have hNotPush : (0x60 ≤ (0xfd : UInt8) && (0xfd : UInt8) ≤ 0x7f) = false := rfl
            simp only [hNotPush, Bool.false_eq_true, ↓reduceIte]
            by_cases hG : (expandMem1 aw offW.toNat szW.toNat).2 ≤ gas <;> simp [hG]
    | seq s1 s2 ih1 ih2 =>
      intro basePc outOpt w cs below hAt hChk hBelow
      dsimp only [checkStmtStack] at hChk
      cases hChk1 : checkStmtStack rank s1 cs.stack.length with
      | error _ => rw [hChk1] at hChk; cases hChk
      | ok o1 =>
        rw [hChk1] at hChk; dsimp only [Bind.bind, Except.bind] at hChk
        cases o1 with
        | none => cases hChk
        | some hMid =>
          have hWf1 := emitStmt_wfCode fnOffsets s1 cs.stack.length (some hMid) hChk1 basePc
          have hWf2 := emitStmt_wfCode fnOffsets s2 hMid outOpt hChk (basePc + stmtByteSize s1)
          have hAt1 : CodeAt code jd basePc (emitStmt fnOffsets s1 basePc) := by
            have hSub := CodeAt.sub (a := []) (b := emitStmt fnOffsets s1 basePc)
              (c := emitStmt fnOffsets s2 (basePc + stmtByteSize s1))
              (by simpa [emitStmt] using hAt) rfl hWf1
            simpa using hSub
          have hAt2 : CodeAt code jd (basePc + stmtByteSize s1)
              (emitStmt fnOffsets s2 (basePc + stmtByteSize s1)) := by
            have hSub := CodeAt.sub (a := emitStmt fnOffsets s1 basePc)
              (b := emitStmt fnOffsets s2 (basePc + stmtByteSize s1)) (c := [])
              (by simpa [emitStmt] using hAt) hWf1 hWf2
            rw [emitStmt_length] at hSub
            exact hSub
          have hSim1 := ih1 basePc (some hMid) w cs below hAt1 hChk1 hBelow
          unfold evalStmt
          cases hEv1 : evalStmt subExec fns env rank s1 below.length w cs with
          | halt res =>
            rw [hEv1] at hSim1
            dsimp only
            exact hSim1
          | cont w1 cs1 =>
            rw [hEv1] at hSim1
            dsimp only
            obtain ⟨hMidEq, hRun1⟩ := hSim1
            injection hMidEq with hMidVal; subst hMidVal
            have hSim2 := ih2 (basePc + stmtByteSize s1) outOpt w1 cs1 below hAt2 hChk hBelow
            cases hEv2 : evalStmt subExec fns env rank s2 below.length w1 cs1 with
            | halt res =>
              rw [hEv2] at hSim2
              dsimp only
              rw [hRun1, hSim2]
            | cont w2 cs2 =>
              rw [hEv2] at hSim2
              dsimp only
              refine ⟨hSim2.1, ?_⟩
              rw [hRun1, hSim2.2]
              simp only [stmtByteSize, Nat.add_assoc]
    | ifNz t e iht ihe =>
      intro basePc outOpt w cs below hAt hChk hBelow
      dsimp only [checkStmtStack] at hChk
      by_cases hLt1 : cs.stack.length < 1
      · simp [hLt1] at hChk
      rcases cs with ⟨_ | ⟨cond, rest⟩, mem, aw, gas, rd⟩
      · simp at hLt1
      simp only [hLt1, ↓reduceIte] at hChk
      have hRestSub : (cond :: rest).length - 1 = rest.length := rfl
      rw [hRestSub] at hChk
      cases htChk : checkStmtStack rank t rest.length with
      | error _ => rw [htChk] at hChk; cases hChk
      | ok rt =>
        rw [htChk] at hChk; dsimp only [Bind.bind, Except.bind] at hChk
        cases heChk : checkStmtStack rank e rest.length with
        | error _ => rw [heChk] at hChk; cases hChk
        | ok re =>
          rw [heChk] at hChk; dsimp only [Bind.bind, Except.bind] at hChk
          let lThen := stmtByteSize t
          let lElse := stmtByteSize e
          let elsePc := basePc + 9 + lThen
          let joinPc := basePc + 10 + lThen + lElse
          have hWfT := emitStmt_wfCode fnOffsets t rest.length rt htChk (basePc + 5)
          have hWfE := emitStmt_wfCode fnOffsets e rest.length re heChk (elsePc + 1)
          let cT := emitStmt fnOffsets t (basePc + 5)
          let cE := emitStmt fnOffsets e (elsePc + 1)
          have hcTLen : cT.length = lThen := emitStmt_length fnOffsets t (basePc + 5)
          have hcELen : cE.length = lElse := emitStmt_length fnOffsets e (elsePc + 1)
          have h15 : CodeAt code jd basePc (0x15 :: (encodePush2 elsePc ++ [0x57] ++ cT ++ encodePush2 joinPc ++ [0x56, 0x5b] ++ cE ++ [0x5b])) := by
            simpa [emitStmt, lThen, lElse, elsePc, joinPc, cT, cE, List.append_assoc] using hAt
          have hPushElse : CodeAt code jd (basePc + 1) (encodePush2 elsePc ++ ([0x57] ++ cT ++ encodePush2 joinPc ++ [0x56, 0x5b] ++ cE ++ [0x5b])) := by
            have hs := CodeAt.sub (a := [0x15]) (b := encodePush2 elsePc ++ ([0x57] ++ cT ++ encodePush2 joinPc ++ [0x56, 0x5b] ++ cE ++ [0x5b])) (c := [])
              (by simpa [emitStmt, lThen, lElse, elsePc, joinPc, cT, cE, List.append_assoc] using hAt) rfl
              (by simp only [List.append_assoc]; refine wfCode_append (encodePush2_wfCode _) (wfCode_append rfl (wfCode_append hWfT (wfCode_append (encodePush2_wfCode _) (wfCode_append rfl (wfCode_append hWfE rfl))))))
            simpa using hs
          have hJumpi : CodeAt code jd (basePc + 4) (0x57 :: (cT ++ encodePush2 joinPc ++ [0x56, 0x5b] ++ cE ++ [0x5b])) := by
            have hs2 := CodeAt.sub (a := [0x15] ++ encodePush2 elsePc) (b := 0x57 :: (cT ++ encodePush2 joinPc ++ [0x56, 0x5b] ++ cE ++ [0x5b])) (c := [])
              (by simpa [emitStmt, lThen, lElse, elsePc, joinPc, cT, cE, List.append_assoc] using hAt) rfl
              (by change wfCode ([0x57] ++ (cT ++ encodePush2 joinPc ++ [0x56, 0x5b] ++ cE ++ [0x5b])) = true
                  simp only [List.append_assoc]; refine wfCode_append rfl (wfCode_append hWfT (wfCode_append (encodePush2_wfCode _) (wfCode_append rfl (wfCode_append hWfE rfl)))))
            have hOff : basePc + ([0x15] ++ encodePush2 elsePc).length = basePc + 4 := by
              simp [encodePush2_length]
            rwa [hOff] at hs2
          have hAtT : CodeAt code jd (basePc + 5) cT := by
            have hs := CodeAt.sub (a := [0x15] ++ encodePush2 elsePc ++ [0x57]) (b := cT) (c := encodePush2 joinPc ++ [0x56, 0x5b] ++ cE ++ [0x5b])
              (by simpa [emitStmt, lThen, lElse, elsePc, joinPc, cT, cE, List.append_assoc] using hAt) rfl hWfT
            have hOff : basePc + ([0x15] ++ encodePush2 elsePc ++ [0x57]).length = basePc + 5 := by
              simp [encodePush2_length]
            rwa [hOff] at hs
          have hPushJoin : CodeAt code jd (basePc + 5 + lThen) (encodePush2 joinPc ++ [0x56]) := by
            have hs := CodeAt.sub (a := [0x15] ++ encodePush2 elsePc ++ [0x57] ++ cT) (b := encodePush2 joinPc ++ [0x56]) (c := [0x5b] ++ cE ++ [0x5b])
              (by simpa [emitStmt, lThen, lElse, elsePc, joinPc, cT, cE, List.append_assoc] using hAt)
              (by simp only [List.append_assoc]; exact wfCode_append rfl (wfCode_append (encodePush2_wfCode _) (wfCode_append rfl hWfT)))
              (wfCode_append (encodePush2_wfCode _) rfl)
            have hOff : basePc + ([0x15] ++ encodePush2 elsePc ++ [0x57] ++ cT).length = basePc + 5 + lThen := by
              simp [encodePush2_length, hcTLen]; omega
            rwa [hOff] at hs
          have hJumpJoin : CodeAt code jd (basePc + 5 + lThen + 3) (0x56 :: []) := by
            have hs := CodeAt.sub (a := encodePush2 joinPc) (b := [0x56]) (c := [])
              (by simpa using hPushJoin) (encodePush2_wfCode _) rfl
            simpa [encodePush2_length] using hs
          have hElseDest : CodeAt code jd elsePc (0x5b :: []) := by
            have hs := CodeAt.sub (a := [0x15] ++ encodePush2 elsePc ++ [0x57] ++ cT ++ encodePush2 joinPc ++ [0x56]) (b := [0x5b]) (c := cE ++ [0x5b])
              (by simpa [emitStmt, lThen, lElse, elsePc, joinPc, cT, cE, List.append_assoc] using hAt)
              (by simp only [List.append_assoc]; exact wfCode_append rfl (wfCode_append (encodePush2_wfCode _) (wfCode_append rfl (wfCode_append hWfT (wfCode_append (encodePush2_wfCode _) rfl)))))
              rfl
            have hOff : basePc + ([0x15] ++ encodePush2 elsePc ++ [0x57] ++ cT ++ encodePush2 joinPc ++ [0x56]).length = elsePc := by
              simp [elsePc, encodePush2_length, hcTLen]; omega
            rwa [hOff] at hs
          have hAtE : CodeAt code jd (elsePc + 1) cE := by
            have hs := CodeAt.sub (a := [0x15] ++ encodePush2 elsePc ++ [0x57] ++ cT ++ encodePush2 joinPc ++ [0x56, 0x5b]) (b := cE) (c := [0x5b])
              (by simpa [emitStmt, lThen, lElse, elsePc, joinPc, cT, cE, List.append_assoc] using hAt)
              (by simp only [List.append_assoc]; exact wfCode_append rfl (wfCode_append (encodePush2_wfCode _) (wfCode_append rfl (wfCode_append hWfT (wfCode_append (encodePush2_wfCode _) rfl)))))
              hWfE
            have hOff : basePc + ([0x15] ++ encodePush2 elsePc ++ [0x57] ++ cT ++ encodePush2 joinPc ++ [0x56, 0x5b]).length = elsePc + 1 := by
              simp [elsePc, encodePush2_length, hcTLen]; omega
            rwa [hOff] at hs
          have hJoinDest : CodeAt code jd joinPc (0x5b :: []) := by
            have hs := CodeAt.sub (a := [0x15] ++ encodePush2 elsePc ++ [0x57] ++ cT ++ encodePush2 joinPc ++ [0x56, 0x5b] ++ cE) (b := [0x5b]) (c := [])
              (by simpa [emitStmt, lThen, lElse, elsePc, joinPc, cT, cE, List.append_assoc] using hAt)
              (by simp only [List.append_assoc]; exact wfCode_append rfl (wfCode_append (encodePush2_wfCode _) (wfCode_append rfl (wfCode_append hWfT (wfCode_append (encodePush2_wfCode _) (wfCode_append rfl hWfE))))))
              rfl
            have hOff : basePc + ([0x15] ++ encodePush2 elsePc ++ [0x57] ++ cT ++ encodePush2 joinPc ++ [0x56, 0x5b] ++ cE).length = joinPc := by
              simp [joinPc, encodePush2_length, hcTLen, hcELen]; omega
            rwa [hOff] at hs
          have hElseJd := hElseDest.isJumpDest
          have hElseLt := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hElseDest.offset_lt_65536
          unfold evalStmt; dsimp only [List.cons_append]
          by_cases hTrap : (gas < 16 || !(1 + rest.length + below.length < maxStackDepth)) = true
          · simp only [hTrap, ↓reduceIte]
            exact if_entry_trap_equiv h15 hPushElse hJumpi hElseJd hElseLt env w cond rest below mem aw gas rd hTrap
          simp only [hTrap, Bool.false_eq_true, ↓reduceIte]
          have hEntryOk : 16 ≤ gas ∧ 1 + rest.length + below.length < maxStackDepth := by
            revert hTrap
            by_cases h1 : gas < 16 <;> by_cases h2 : 1 + rest.length + below.length < maxStackDepth <;> simp [h1, h2] <;> omega
          have hStepPrefix :
              evmRun subExec code jd env w
                { pc := basePc, core := { stack := cond :: (rest ++ below), mem := mem, activeWords := aw, gas := gas, returndata := rd } } =
              evmRun subExec code jd env w
                { pc := if cond == 0#256 then elsePc else basePc + 5,
                  core := { stack := rest ++ below, mem := mem, activeWords := aw, gas := gas - 16, returndata := rd } } := by
            rw [evmStep_at_iszero h15]
            have hG3 : 3 ≤ gas := by omega
            simp only [hG3, ↓reduceIte]
            rw [evmStep_at_push2 hPushElse hElseLt]
            dsimp only
            have hLen1 : (boolWord (cond == 0#256) :: (rest ++ below)).length = 1 + rest.length + below.length := by simp; omega
            rw [hLen1]
            have hOk2 : (3 ≤ gas - 3 && 1 + rest.length + below.length < maxStackDepth) = true := by
              simp [hEntryOk.2]; omega
            simp only [hOk2, ↓reduceIte]
            rw [evmStep_at_jumpi hJumpi hElseJd hElseLt, boolWord_eq_zero_ne_zero]
            have hG10 : 10 ≤ gas - 3 - 3 := by omega
            have hSub : gas - 3 - 3 - 10 = gas - 16 := by omega
            have hPc5 : basePc + 4 + 1 = basePc + 5 := by omega
            simp only [hG10, ↓reduceIte, hSub, hPc5]
          by_cases hNz : (cond != 0#256) = true
          · have hNotZ : (cond == 0#256) = false := by
              cases hEq : cond == 0#256
              · rfl
              · have : (cond != 0#256) = false := by simpa [bne] using hEq
                rw [this] at hNz; cases hNz
            simp only [hNz, ↓reduceIte]
            rw [hStepPrefix]
            simp only [hNotZ, Bool.false_eq_true, ↓reduceIte]
            have hSimT := iht (basePc + 5) rt w
              { stack := rest, mem := mem, activeWords := aw, gas := gas - 16, returndata := rd }
              below hAtT htChk hBelow
            cases hEvT : evalStmt subExec fns env rank t below.length w
                { stack := rest, mem := mem, activeWords := aw, gas := gas - 16, returndata := rd } with
            | halt res =>
              rw [hEvT] at hSimT; exact hSimT
            | cont w1 cs1 =>
              rw [hEvT] at hSimT
              obtain ⟨hrtEq, hRunT⟩ := hSimT
              subst hrtEq
              have hOutEq : outOpt = some cs1.stack.length := by
                cases re with
                | none => injection hChk with hEq; exact hEq.symm
                | some he =>
                  by_cases hSame : (cs1.stack.length == he) = true
                  · simp only [hSame, ↓reduceIte] at hChk
                    injection hChk with hEq
                    exact hEq.symm
                  · simp [hSame] at hChk
              rw [hRunT]
              have hExit := jump_to_jd_step (subExec := subExec) hPushJoin hJumpJoin hJoinDest env w1 cs1 below
              rw [hExit]
              by_cases hExitTrap : (cs1.gas < 12 || !(cs1.stack.length + below.length < maxStackDepth)) = true
              · simp [hExitTrap]
              · simp only [hExitTrap, Bool.false_eq_true, ↓reduceIte]
                refine ⟨hOutEq, ?_⟩
                have hJoinEnd : joinPc + 1 = basePc + stmtByteSize (.ifNz t e) := by
                  simp [joinPc, lThen, lElse, stmtByteSize]; omega
                rw [hJoinEnd]
          · have hIsZ : (cond == 0#256) = true := by
              cases hEq : cond == 0#256
              · have : (cond != 0#256) = true := by simpa [bne] using hEq
                exact absurd this hNz
              · rfl
            simp only [hNz, Bool.false_eq_true, ↓reduceIte]
            rw [hStepPrefix]
            simp only [hIsZ, ↓reduceIte]
            rw [evmStep_at_jumpdest hElseDest]
            dsimp only
            by_cases hG17 : gas < 17
            · have hNot1 : ¬ (1 ≤ gas - 16) := by omega
              simp [hG17, hNot1]
            · have hG1 : 1 ≤ gas - 16 := by omega
              have hSub17 : gas - 16 - 1 = gas - 17 := by omega
              simp only [hG17, hG1, ↓reduceIte, hSub17]
              have hSimE := ihe (elsePc + 1) re w
                { stack := rest, mem := mem, activeWords := aw, gas := gas - 17, returndata := rd }
                below hAtE heChk hBelow
              cases hEvE : evalStmt subExec fns env rank e below.length w
                  { stack := rest, mem := mem, activeWords := aw, gas := gas - 17, returndata := rd } with
              | halt res =>
                rw [hEvE] at hSimE; exact hSimE
              | cont w1 cs1 =>
                rw [hEvE] at hSimE
                obtain ⟨hreEq, hRunE⟩ := hSimE
                subst hreEq
                have hOutEq : outOpt = some cs1.stack.length := by
                  cases rt with
                  | none => injection hChk with hEq; exact hEq.symm
                  | some ht =>
                    by_cases hSame : (ht == cs1.stack.length) = true
                    · have hEqLen : ht = cs1.stack.length := beq_iff_eq.mp hSame
                      simp only [hSame, ↓reduceIte] at hChk
                      injection hChk with hEq
                      rw [← hEq, hEqLen]
                    · simp [hSame] at hChk
                have hJoinAt : elsePc + 1 + lElse = joinPc := by simp [elsePc, joinPc]; omega
                rw [hRunE, hJoinAt, evmStep_at_jumpdest hJoinDest]
                dsimp only
                by_cases h1 : cs1.gas < 1
                · have hNot1 : ¬ (1 ≤ cs1.gas) := by omega
                  simp [h1, hNot1]
                · have hGe1 : 1 ≤ cs1.gas := by omega
                  simp only [h1, hGe1, ↓reduceIte]
                  refine ⟨hOutEq, ?_⟩
                  have hJoinEnd : joinPc + 1 = basePc + stmtByteSize (.ifNz t e) := by
                    simp [joinPc, lThen, lElse, stmtByteSize]; omega
                  rw [hJoinEnd]
    | whileNz c b ihc ihb =>
      intro basePc outOpt w cs below hAt hChk hBelow
      dsimp only [checkStmtStack] at hChk
      cases hcChk : checkStmtStack rank c cs.stack.length with
      | error _ => rw [hcChk] at hChk; cases hChk
      | ok rc =>
        rw [hcChk] at hChk; dsimp only [Bind.bind, Except.bind] at hChk
        cases rc with
        | none => cases hChk
        | some hCond =>
          by_cases hNe : (hCond != cs.stack.length + 1) = true; · simp [hNe] at hChk
          have hCondEq : hCond = cs.stack.length + 1 := by
            cases hEq : hCond == cs.stack.length + 1
            · have : (hCond != cs.stack.length + 1) = true := by simpa [bne] using hEq
              exact absurd this hNe
            · exact beq_iff_eq.mp hEq
          subst hCondEq
          simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hChk
          cases hbChk : checkStmtStack rank b cs.stack.length with
          | error _ => rw [hbChk] at hChk; cases hChk
          | ok rb =>
            rw [hbChk] at hChk; dsimp only [Bind.bind, Except.bind] at hChk
            have hOutEq : outOpt = some cs.stack.length := by
              cases rb with
              | none => injection hChk with hEq; exact hEq.symm
              | some hb =>
                by_cases hSame : (hb == cs.stack.length) = true
                · simp only [hSame, ↓reduceIte] at hChk
                  injection hChk with hEq
                  exact hEq.symm
                · simp [hSame] at hChk
            let lCond := stmtByteSize c
            let lBody := stmtByteSize b
            let exitPc := basePc + 10 + lCond + lBody
            let cC := emitStmt fnOffsets c (basePc + 1)
            let cB := emitStmt fnOffsets b (basePc + 6 + lCond)
            have hcCLen : cC.length = lCond := emitStmt_length fnOffsets c (basePc + 1)
            have hcBLen : cB.length = lBody := emitStmt_length fnOffsets b (basePc + 6 + lCond)
            have hWfC := emitStmt_wfCode fnOffsets c cs.stack.length _ hcChk (basePc + 1)
            have hWfB := emitStmt_wfCode fnOffsets b cs.stack.length rb hbChk (basePc + 6 + lCond)
            have hLoopDest : CodeAt code jd basePc (0x5b :: (cC ++ [0x15] ++ encodePush2 exitPc ++ [0x57] ++ cB ++ encodePush2 basePc ++ [0x56, 0x5b])) := by
              simpa [emitStmt, lCond, lBody, exitPc, cC, cB, List.append_assoc] using hAt
            have hAtC : CodeAt code jd (basePc + 1) cC := by
              have hs := CodeAt.sub (a := [0x5b]) (b := cC) (c := [0x15] ++ encodePush2 exitPc ++ [0x57] ++ cB ++ encodePush2 basePc ++ [0x56, 0x5b])
                (by simpa [emitStmt, lCond, lBody, exitPc, cC, cB, List.append_assoc] using hAt) rfl hWfC
              simpa using hs
            have h15 : CodeAt code jd (basePc + 1 + lCond) (0x15 :: (encodePush2 exitPc ++ [0x57] ++ cB ++ encodePush2 basePc ++ [0x56, 0x5b])) := by
              have hs := CodeAt.sub (a := [0x5b] ++ cC) (b := 0x15 :: (encodePush2 exitPc ++ [0x57] ++ cB ++ encodePush2 basePc ++ [0x56, 0x5b])) (c := [])
                (by simpa [emitStmt, lCond, lBody, exitPc, cC, cB, List.append_assoc] using hAt)
                (wfCode_append rfl hWfC)
                (by change wfCode ([0x15] ++ (encodePush2 exitPc ++ [0x57] ++ cB ++ encodePush2 basePc ++ [0x56, 0x5b])) = true
                    simp only [List.append_assoc]; exact wfCode_append rfl (wfCode_append (encodePush2_wfCode _) (wfCode_append rfl (wfCode_append hWfB (wfCode_append (encodePush2_wfCode _) rfl)))))
              have hOff : basePc + ([0x5b] ++ cC).length = basePc + 1 + lCond := by simp [hcCLen]; omega
              rwa [hOff] at hs
            have hPushExit : CodeAt code jd (basePc + 1 + lCond + 1) (encodePush2 exitPc ++ ([0x57] ++ cB ++ encodePush2 basePc ++ [0x56, 0x5b])) := by
              have hs := CodeAt.sub (a := [0x15]) (b := encodePush2 exitPc ++ ([0x57] ++ cB ++ encodePush2 basePc ++ [0x56, 0x5b])) (c := [])
                (by simpa [List.append_assoc] using h15) rfl
                (by simp only [List.append_assoc]; exact wfCode_append (encodePush2_wfCode _) (wfCode_append rfl (wfCode_append hWfB (wfCode_append (encodePush2_wfCode _) rfl))))
              simpa using hs
            have hJumpi : CodeAt code jd (basePc + 1 + lCond + 4) (0x57 :: (cB ++ encodePush2 basePc ++ [0x56, 0x5b])) := by
              have hs := CodeAt.sub (a := [0x15] ++ encodePush2 exitPc) (b := 0x57 :: (cB ++ encodePush2 basePc ++ [0x56, 0x5b])) (c := [])
                (by simpa [List.append_assoc] using h15) rfl
                (by change wfCode ([0x57] ++ (cB ++ encodePush2 basePc ++ [0x56, 0x5b])) = true
                    simp only [List.append_assoc]; exact wfCode_append rfl (wfCode_append hWfB (wfCode_append (encodePush2_wfCode _) rfl)))
              simpa [encodePush2_length] using hs
            have hAtB : CodeAt code jd (basePc + 6 + lCond) cB := by
              have hs := CodeAt.sub (a := [0x5b] ++ cC ++ [0x15] ++ encodePush2 exitPc ++ [0x57]) (b := cB) (c := encodePush2 basePc ++ [0x56, 0x5b])
                (by simpa [emitStmt, lCond, lBody, exitPc, cC, cB, List.append_assoc] using hAt)
                (by simp only [List.append_assoc]; exact wfCode_append rfl (wfCode_append hWfC (wfCode_append rfl (wfCode_append (encodePush2_wfCode _) rfl))))
                hWfB
              have hOff : basePc + ([0x5b] ++ cC ++ [0x15] ++ encodePush2 exitPc ++ [0x57]).length = basePc + 6 + lCond := by
                simp [hcCLen, encodePush2_length]; omega
              rwa [hOff] at hs
            have hPushLoop : CodeAt code jd (basePc + 6 + lCond + lBody) (encodePush2 basePc ++ [0x56]) := by
              have hs := CodeAt.sub (a := [0x5b] ++ cC ++ [0x15] ++ encodePush2 exitPc ++ [0x57] ++ cB) (b := encodePush2 basePc ++ [0x56]) (c := [0x5b])
                (by simpa [emitStmt, lCond, lBody, exitPc, cC, cB, List.append_assoc] using hAt)
                (by simp only [List.append_assoc]; exact wfCode_append rfl (wfCode_append hWfC (wfCode_append rfl (wfCode_append (encodePush2_wfCode _) (wfCode_append rfl hWfB)))))
                (wfCode_append (encodePush2_wfCode _) rfl)
              have hOff : basePc + ([0x5b] ++ cC ++ [0x15] ++ encodePush2 exitPc ++ [0x57] ++ cB).length = basePc + 6 + lCond + lBody := by
                simp [hcCLen, hcBLen, encodePush2_length]; omega
              rwa [hOff] at hs
            have hJumpLoop : CodeAt code jd (basePc + 6 + lCond + lBody + 3) (0x56 :: []) := by
              have hs := CodeAt.sub (a := encodePush2 basePc) (b := [0x56]) (c := [])
                (by simpa using hPushLoop) (encodePush2_wfCode _) rfl
              simpa [encodePush2_length] using hs
            have hExitDest : CodeAt code jd exitPc (0x5b :: []) := by
              have hs := CodeAt.sub (a := [0x5b] ++ cC ++ [0x15] ++ encodePush2 exitPc ++ [0x57] ++ cB ++ encodePush2 basePc ++ [0x56]) (b := [0x5b]) (c := [])
                (by simpa [emitStmt, lCond, lBody, exitPc, cC, cB, List.append_assoc] using hAt)
                (by simp only [List.append_assoc]; exact wfCode_append rfl (wfCode_append hWfC (wfCode_append rfl (wfCode_append (encodePush2_wfCode _) (wfCode_append rfl (wfCode_append hWfB (wfCode_append (encodePush2_wfCode _) rfl)))))))
                rfl
              have hOff : basePc + ([0x5b] ++ cC ++ [0x15] ++ encodePush2 exitPc ++ [0x57] ++ cB ++ encodePush2 basePc ++ [0x56]).length = exitPc := by
                simp [exitPc, hcCLen, hcBLen, encodePush2_length]; omega
              rwa [hOff] at hs
            have hExitJd := hExitDest.isJumpDest
            have hExitLt := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hExitDest.offset_lt_65536
            have hLoopSim : ∀ (fuel : Nat) (wCur : WorldState) (csCur : CoreState),
                csCur.stack.length = cs.stack.length →
                csCur.gas < fuel →
                match evalWhileLoop (evalStmt subExec fns env rank c below.length)
                    (evalStmt subExec fns env rank b below.length) below.length fuel wCur csCur with
                | .halt res =>
                    evmRun subExec code jd env wCur
                      { pc := basePc, core := { csCur with stack := csCur.stack ++ below } } = res
                | .cont w' cs' =>
                    outOpt = some cs'.stack.length ∧
                    evmRun subExec code jd env wCur
                      { pc := basePc, core := { csCur with stack := csCur.stack ++ below } } =
                    evmRun subExec code jd env w'
                      { pc := basePc + stmtByteSize (.whileNz c b), core := { cs' with stack := cs'.stack ++ below } } := by
              intro fuel
              induction fuel with
              | zero => intros _ _ _ hLt; exact absurd hLt (Nat.not_lt_zero _)
              | succ fuel' ihFuel =>
                intro wCur csCur hLenCur hFuelLt
                unfold evalWhileLoop
                rw [evmStep_at_jumpdest hLoopDest]; dsimp only
                by_cases hG1 : csCur.gas < 1
                · have hNot1 : ¬ (1 ≤ csCur.gas) := by omega
                  simp [hG1, hNot1]
                have hGe1 : 1 ≤ csCur.gas := by omega
                simp only [hG1, hGe1, ↓reduceIte]
                have hcChkCur : checkStmtStack rank c ({ csCur with gas := csCur.gas - 1 }.stack.length) = .ok (some (cs.stack.length + 1)) := by
                  dsimp only; rwa [hLenCur]
                have hSimC := ihc (basePc + 1) (some (cs.stack.length + 1)) wCur
                  { csCur with gas := csCur.gas - 1 } below hAtC hcChkCur hBelow
                cases hEvC : evalStmt subExec fns env rank c below.length wCur { csCur with gas := csCur.gas - 1 } with
                | halt res => rw [hEvC] at hSimC; exact hSimC
                | cont wCond csCond =>
                  rw [hEvC] at hSimC
                  obtain ⟨hCondLenOpt, hRunC⟩ := hSimC
                  have hCondGasLe := evalStmt_gas_le subExec fns env rank c below.length _ _ _ _ hEvC
                  dsimp only at hCondGasLe
                  injection hCondLenOpt with hCondLen
                  rcases csCond with ⟨_ | ⟨cond, rest⟩, memC, awC, gasC, rdC⟩
                  · simp at hCondLen
                  dsimp only at hCondLen hCondGasLe hRunC ⊢
                  have hRestLen : rest.length = cs.stack.length := by simp at hCondLen; omega
                  rw [hRunC]
                  dsimp only [List.cons_append]
                  by_cases hTrap : (gasC < 16 || !(1 + rest.length + below.length < maxStackDepth)) = true
                  · simp only [hTrap, ↓reduceIte]
                    exact if_entry_trap_equiv h15 hPushExit hJumpi hExitJd hExitLt env wCond cond rest below memC awC gasC rdC hTrap
                  simp only [hTrap, Bool.false_eq_true, ↓reduceIte]
                  have hEntryOk : 16 ≤ gasC ∧ 1 + rest.length + below.length < maxStackDepth := by
                    revert hTrap
                    by_cases h1 : gasC < 16 <;> by_cases h2 : 1 + rest.length + below.length < maxStackDepth <;> simp [h1, h2] <;> omega
                  have hStepBr :
                      evmRun subExec code jd env wCond
                        { pc := basePc + 1 + lCond, core := { stack := cond :: (rest ++ below), mem := memC, activeWords := awC, gas := gasC, returndata := rdC } } =
                      evmRun subExec code jd env wCond
                        { pc := if cond == 0#256 then exitPc else basePc + 6 + lCond,
                          core := { stack := rest ++ below, mem := memC, activeWords := awC, gas := gasC - 16, returndata := rdC } } := by
                    rw [evmStep_at_iszero h15]
                    have hG3 : 3 ≤ gasC := by omega
                    simp only [hG3, ↓reduceIte]
                    rw [evmStep_at_push2 hPushExit hExitLt]; dsimp only
                    have hL1 : (boolWord (cond == 0#256) :: (rest ++ below)).length = 1 + rest.length + below.length := by simp; omega
                    rw [hL1]
                    have hOk2 : (3 ≤ gasC - 3 && 1 + rest.length + below.length < maxStackDepth) = true := by
                      simp [hEntryOk.2]; omega
                    simp only [hOk2, ↓reduceIte]
                    rw [evmStep_at_jumpi hJumpi hExitJd hExitLt, boolWord_eq_zero_ne_zero]
                    have hG10 : 10 ≤ gasC - 3 - 3 := by omega
                    have hSub : gasC - 3 - 3 - 10 = gasC - 16 := by omega
                    have hPcB : basePc + 1 + lCond + 4 + 1 = basePc + 6 + lCond := by omega
                    simp only [hG10, ↓reduceIte, hSub, hPcB]
                  rw [hStepBr]
                  by_cases hZero : (cond == 0#256) = true
                  · simp only [hZero, ↓reduceIte]
                    rw [evmStep_at_jumpdest hExitDest]; dsimp only
                    by_cases h17 : gasC < 17
                    · have hNot1 : ¬ (1 ≤ gasC - 16) := by omega
                      simp [h17, hNot1]
                    · have hGe1' : 1 ≤ gasC - 16 := by omega
                      have hSub17 : gasC - 16 - 1 = gasC - 17 := by omega
                      simp only [h17, hGe1', ↓reduceIte, hSub17]
                      refine ⟨by rw [hOutEq, hRestLen], ?_⟩
                      have hEnd : exitPc + 1 = basePc + stmtByteSize (.whileNz c b) := by
                        simp [exitPc, lCond, lBody, stmtByteSize]; omega
                      rw [hEnd]
                  · simp only [hZero, Bool.false_eq_true, ↓reduceIte]
                    have hbChkCur : checkStmtStack rank b rest.length = .ok rb := by rwa [hRestLen]
                    have hSimB := ihb (basePc + 6 + lCond) rb wCond
                      { stack := rest, mem := memC, activeWords := awC, gas := gasC - 16, returndata := rdC }
                      below hAtB hbChkCur hBelow
                    cases hEvB : evalStmt subExec fns env rank b below.length wCond
                        { stack := rest, mem := memC, activeWords := awC, gas := gasC - 16, returndata := rdC } with
                    | halt res => rw [hEvB] at hSimB; exact hSimB
                    | cont wAfter csAfter =>
                      rw [hEvB] at hSimB
                      obtain ⟨hrbEq, hRunB⟩ := hSimB
                      have hBodyGasLe := evalStmt_gas_le subExec fns env rank b below.length _ _ _ _ hEvB
                      dsimp only at hBodyGasLe
                      have hAfterLen : csAfter.stack.length = cs.stack.length := by
                        subst hrbEq
                        by_cases hSame : (csAfter.stack.length == cs.stack.length) = true
                        · exact beq_iff_eq.mp hSame
                        · simp [hSame] at hChk
                      rw [hRunB, back_jump_step hPushLoop hJumpLoop hLoopDest]
                      by_cases hBack : (csAfter.gas < 11 || !(csAfter.stack.length + below.length < maxStackDepth)) = true
                      · simp [hBack]
                      · simp only [hBack, Bool.false_eq_true, ↓reduceIte]
                        exact ihFuel wAfter { csAfter with gas := csAfter.gas - 11 } hAfterLen (by dsimp only; omega)
            unfold evalStmt
            exact hLoopSim (cs.gas + 1) w cs rfl (by omega)
    | callFn idx =>
      intro basePc outOpt w cs below hAt hChk hBelow
      dsimp only [checkStmtStack] at hChk
      by_cases hLt : idx < rank
      · simp only [hLt, ↓reduceIte, Pure.pure, Except.pure, Except.ok.injEq] at hChk
        cases rank with
        | zero => exact absurd hLt (Nat.not_lt_zero _)
        | succ r =>
          obtain ⟨fn, hFnGet, hFnValid, ⟨hFnAt⟩⟩ := hFns idx hLt
          let fnPc := fnOffsets.getD idx 0
          have hPushRet : CodeAt code jd basePc (encodePush2 (basePc + 7) ++ (encodePush2 fnPc ++ [0x56, 0x5b])) := by
            simpa [emitStmt, fnPc, List.append_assoc] using hAt
          have hPushFn : CodeAt code jd (basePc + 3) (encodePush2 fnPc ++ [0x56, 0x5b]) := by
            have hs := CodeAt.sub (a := encodePush2 (basePc + 7)) (b := encodePush2 fnPc ++ [0x56, 0x5b]) (c := [])
              (by simpa [emitStmt, fnPc, List.append_assoc] using hAt)
              (encodePush2_wfCode _) (wfCode_append (encodePush2_wfCode _) rfl)
            simpa [encodePush2_length] using hs
          have hCallJump : CodeAt code jd (basePc + 6) (0x56 :: [0x5b]) := by
            have hs := CodeAt.sub (a := encodePush2 (basePc + 7) ++ encodePush2 fnPc) (b := [0x56, 0x5b]) (c := [])
              (by simpa [emitStmt, fnPc, List.append_assoc] using hAt)
              (wfCode_append (encodePush2_wfCode _) (encodePush2_wfCode _)) rfl
            have hOff : basePc + (encodePush2 (basePc + 7) ++ encodePush2 fnPc).length = basePc + 6 := by
              simp [encodePush2_length]
            rwa [hOff] at hs
          have hRetDest : CodeAt code jd (basePc + 7) (0x5b :: []) := by
            have hs := CodeAt.sub (a := encodePush2 (basePc + 7) ++ encodePush2 fnPc ++ [0x56]) (b := [0x5b]) (c := [])
              (by simpa [emitStmt, fnPc, List.append_assoc] using hAt)
              (wfCode_append (wfCode_append (encodePush2_wfCode _) (encodePush2_wfCode _)) rfl) rfl
            have hOff : basePc + (encodePush2 (basePc + 7) ++ encodePush2 fnPc ++ [0x56]).length = basePc + 7 := by
              simp [encodePush2_length]
            rwa [hOff] at hs
          unfold checkFnValid at hFnValid
          cases hBodyChk : checkStmtStack idx fn.body 0 with
          | error _ => rw [hBodyChk] at hFnValid; cases hFnValid
          | ok fnOut =>
            rw [hBodyChk] at hFnValid; dsimp only [Bind.bind, Except.bind] at hFnValid
            have hWfBody := emitStmt_wfCode fnOffsets fn.body 0 fnOut hBodyChk (fnPc + 1)
            have hFnDest : CodeAt code jd fnPc (0x5b :: (emitStmt fnOffsets fn.body (fnPc + 1) ++ [0x56])) := by
              simpa [fnPc, List.append_assoc] using hFnAt
            have hFnAtPc : CodeAt code jd fnPc ([0x5b] ++ emitStmt fnOffsets fn.body (fnPc + 1) ++ [0x56]) := hFnAt
            have hBodyAt : CodeAt code jd (fnPc + 1) (emitStmt fnOffsets fn.body (fnPc + 1)) := by
              have hs := CodeAt.sub (basePc := fnPc) (a := [0x5b]) (b := emitStmt fnOffsets fn.body (fnPc + 1)) (c := [0x56])
                (by rw [List.append_assoc] at hFnAtPc; exact hFnAtPc) rfl hWfBody
              exact hs
            have hRetJump : CodeAt code jd (fnPc + 1 + stmtByteSize fn.body) (0x56 :: []) := by
              have hs := CodeAt.sub (basePc := fnPc) (a := [0x5b] ++ emitStmt fnOffsets fn.body (fnPc + 1)) (b := [0x56]) (c := [])
                (by have h1 : ([0x5b] ++ emitStmt fnOffsets fn.body (fnPc + 1) ++ [0x56]) ++ [] =
                        [0x5b] ++ emitStmt fnOffsets fn.body (fnPc + 1) ++ [0x56] := List.append_nil _
                    rw [← h1] at hFnAtPc
                    exact hFnAtPc)
                (wfCode_append rfl hWfBody) rfl
              have hOff : fnPc + ([0x5b] ++ emitStmt fnOffsets fn.body (fnPc + 1)).length = fnPc + 1 + stmtByteSize fn.body := by
                simp [emitStmt_length]; omega
              rwa [hOff] at hs
            unfold evalStmt
            simp only [hLt, ↓reduceIte, hFnGet]
            rw [call_entry_step hPushRet hPushFn hCallJump hRetDest hFnDest]
            by_cases hTrap : (cs.gas < 15 || !(cs.stack.length + below.length + 1 < maxStackDepth)) = true
            · simp [hTrap]
            simp only [hTrap, Bool.false_eq_true, ↓reduceIte]
            have hEntryOk : 15 ≤ cs.gas ∧ cs.stack.length + below.length + 1 < maxStackDepth := by
              revert hTrap
              by_cases h1 : cs.gas < 15 <;> by_cases h2 : cs.stack.length + below.length + 1 < maxStackDepth <;> simp [h1, h2] <;> omega
            let calleeBelow := BitVec.ofNat 256 (basePc + 7) :: (cs.stack ++ below)
            have hCalleeBelowLen : calleeBelow.length = below.length + 1 + cs.stack.length := by
              simp [calleeBelow]; omega
            have hCalleeCap : calleeBelow.length ≤ maxStackDepth := by omega
            have hSimBody := ihRank idx hLt (FnsAt.mono hFns (Nat.le_of_lt hLt))
              fn.body (fnPc + 1) fnOut w { cs with stack := [], gas := cs.gas - 15 } calleeBelow
              hBodyAt hBodyChk hCalleeCap
            rw [hCalleeBelowLen] at hSimBody
            dsimp only [List.nil_append] at hSimBody
            cases hEvBody : evalStmt subExec fns env idx fn.body (below.length + 1 + cs.stack.length) w
                { cs with stack := [], gas := cs.gas - 15 } with
            | halt res =>
              rw [hEvBody] at hSimBody; exact hSimBody
            | cont wRet csRet =>
              rw [hEvBody] at hSimBody
              obtain ⟨hFnOutEq, hRunBody⟩ := hSimBody
              subst hFnOutEq
              have hRetEmpty : csRet.stack = [] := by
                by_cases hZ : (csRet.stack.length == 0) = true
                · exact List.eq_nil_of_length_eq_zero (beq_iff_eq.mp hZ)
                · simp [hZ] at hFnValid
              rw [hRunBody]
              rcases csRet with ⟨stkR, memR, awR, gasR, rdR⟩
              dsimp only at hRetEmpty ⊢
              subst hRetEmpty
              dsimp only [List.nil_append, calleeBelow]
              have hRetJd := hRetDest.isJumpDest
              have hRetLt := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hRetDest.offset_lt_65536
              rw [evmStep_at_jump hRetJump hRetJd hRetLt]
              by_cases h9 : gasR < 9
              · simp only [h9, ↓reduceIte]
                by_cases h8 : 8 ≤ gasR
                · simp only [h8, ↓reduceIte]
                  rw [evmStep_at_jumpdest hRetDest]; dsimp only
                  have hNot1 : ¬ (1 ≤ gasR - 8) := by omega
                  simp [hNot1]
                · simp [h8]
              · have h8 : 8 ≤ gasR := by omega
                simp only [h9, h8, ↓reduceIte]
                rw [evmStep_at_jumpdest hRetDest]; dsimp only
                have h1 : 1 ≤ gasR - 8 := by omega
                have hSub9 : gasR - 8 - 1 = gasR - 9 := by omega
                have hEnd : basePc + 7 + 1 = basePc + stmtByteSize (.callFn idx) := by rfl
                simp only [h1, ↓reduceIte, hSub9, hEnd]
                exact ⟨hChk.symm, trivial⟩
      · simp [hLt] at hChk

/-! ## 5. Top-Level Layout Assembly & Master `evmCompile_sound` Theorem -/

/-- Multi-depth exact compiler soundness (`evmCompile_sound_depth`). -/
theorem evmCompile_sound_depth (depth : Nat) (prog : EvmProg) (code : ByteArray)
    (hComp : EvmProg.compile prog = .ok code)
    (env : CallEnv) (w : WorldState) (gas : Nat) :
    evmExecFrameDepth depth code env w gas = EvmProg.evalDepth depth prog env w gas := by
  unfold EvmProg.compile at hComp
  cases hProgOk : checkProgValid prog with
  | error _ => rw [hProgOk] at hComp; cases hComp
  | ok mainOut =>
    rw [hProgOk] at hComp; dsimp only [Bind.bind, Except.bind] at hComp
    let mainStopSize := stmtByteSize prog.main + 1
    let fnOffsets := computeFnOffsets mainStopSize prog.fns
    let mainBytes := emitStmt fnOffsets prog.main 0 ++ [0x00]
    let fnBytes := emitFnsFrom fnOffsets prog.fns.toList mainStopSize
    let allBytes := mainBytes ++ fnBytes
    by_cases hOver : maxCodeSize < allBytes.length
    · simp only [mainStopSize, fnOffsets, mainBytes, fnBytes, allBytes, hOver, ↓reduceIte] at hComp
      cases hComp
    simp only [mainStopSize, fnOffsets, mainBytes, fnBytes, allBytes, hOver, ↓reduceIte,
      Except.ok.injEq] at hComp
    have hCodeData : code.data.toList = allBytes := by rw [← hComp]
    have hCodeCap : code.size ≤ maxCodeSize := by
      have : code.size = allBytes.length := by rw [← hComp]; rfl
      omega
    unfold checkProgValid at hProgOk
    cases hFnsOk : checkFnsAux prog.fns prog.fns.size with
    | error _ => rw [hFnsOk] at hProgOk; cases hProgOk
    | ok u =>
      cases u
      rw [hFnsOk] at hProgOk; dsimp only [Bind.bind, Except.bind] at hProgOk
      have hWfMain := emitStmt_wfCode fnOffsets prog.main 0 mainOut hProgOk 0
      have hWfMainStop : wfCode mainBytes = true := wfCode_append hWfMain rfl
      have hMainStopLen : mainBytes.length = mainStopSize := by
        simp [mainBytes, mainStopSize, emitStmt_length]
      let jd := scanJumpDests code
      have hMainAt : CodeAt code jd 0 (emitStmt fnOffsets prog.main 0) := {
        pre := []
        suf := [0x00] ++ fnBytes
        eqBytes := by simpa [allBytes, mainBytes, List.append_assoc] using hCodeData
        preLen := rfl
        wfPre := rfl
        wfFrag := hWfMain
        eqJd := rfl
        sizeCap := hCodeCap
      }
      have hStopAt : CodeAt code jd (stmtByteSize prog.main) (0x00 :: []) := {
        pre := emitStmt fnOffsets prog.main 0
        suf := fnBytes
        eqBytes := by simpa [allBytes, mainBytes, List.append_assoc] using hCodeData
        preLen := emitStmt_length fnOffsets prog.main 0
        wfPre := hWfMain
        wfFrag := rfl
        eqJd := rfl
        sizeCap := hCodeCap
      }
      have hFnsAt : FnsAt code jd fnOffsets prog.fns prog.fns.size := by
        intro j hj
        let fn := prog.fns[j]
        have hArrGet : prog.fns[j]? = some fn := getElem?_pos prog.fns j hj
        have hListGet : prog.fns.toList[j]? = some fn := by
          have hEq : prog.fns[j]? = prog.fns.toList[j]? := by simp [hj]
          rwa [← hEq]
        have hValid := checkFnsAux_get prog.fns.size hFnsOk j fn hj hArrGet
        have hLayout := fnsAt_from_list (code := code) (jd := jd) (fnOffsets := fnOffsets)
          rfl hCodeCap prog.fns.toList [] [] mainBytes
          (by rw [hMainStopLen]; simpa using computeFnOffsets_toList mainStopSize prog.fns)
          rfl
          (by rw [hMainStopLen]; exact hCodeData)
          hWfMainStop
          (fun i f hi => by
            have hiLt : i < prog.fns.size := (List.getElem?_eq_some_iff.mp hi).1
            have hiArr : prog.fns[i]? = some f := by
              have hEq : prog.fns[i]? = prog.fns.toList[i]? := by simp [hiLt]
              rwa [hEq]
            dsimp only [List.length_nil]; rw [Nat.zero_add]
            exact checkFnsAux_get prog.fns.size hFnsOk i f hiLt hiArr)
          j fn hListGet
        dsimp only [List.length_nil] at hLayout
        rw [Nat.zero_add] at hLayout
        exact ⟨fn, hArrGet, hValid, hLayout⟩
      let subExec : Option SubCallFn :=
        match depth with
        | 0 => none
        | d + 1 => some (evmExecFrameDepth d)
      have hExecEq : evmExecFrameDepth depth code env w gas =
          evmRun subExec code jd env w (MachineState.init gas) := by
        cases depth <;> rfl
      rw [hExecEq]
      change evmRun subExec code jd env w (MachineState.init gas) =
        match evalStmt subExec prog.fns env prog.fns.size prog.main 0 w (MachineState.init gas).core with
        | .halt res => res
        | .cont w' cs' => .returnOut w' ByteArray.empty cs'.gas
      have hSim := emitStmt_correct subExec code jd fnOffsets prog.fns env
        prog.fns.size hFnsAt prog.main 0 mainOut w (MachineState.init gas).core []
        hMainAt hProgOk (Nat.zero_le _)
      dsimp only [List.length_nil] at hSim
      cases hEv : evalStmt subExec prog.fns env prog.fns.size prog.main 0 w (MachineState.init gas).core with
      | halt res =>
        rw [hEv] at hSim
        dsimp only
        simp only [List.append_nil] at hSim
        exact hSim
      | cont w' cs' =>
        rw [hEv] at hSim
        obtain ⟨_, hRun⟩ := hSim
        dsimp only
        simp only [List.append_nil] at hRun
        have hInit : ({ pc := 0, core := (MachineState.init gas).core } : MachineState) = MachineState.init gas := rfl
        rw [hInit, Nat.zero_add] at hRun
        rw [hRun]
        exact evmStep_at_stop hStopAt env w' cs'

/-- **Master Verified Structured EVM Compiler Soundness Theorem (`evmCompile_sound`):**
    Any structured `EvmProg` accepted by `EvmProg.compile prog = .ok code` executes identically
    (`=`, including exact remaining gas, memory, logs, returndata, persistent `storage`, EIP-1153
    transient `tstorage`, and ETH `balances`) on raw Cancun/Osaka bytecode `evmExecFrame` and on
    the structured operational semantics `EvmProg.eval`. -/
theorem evmCompile_sound (prog : EvmProg) (code : ByteArray)
    (hComp : EvmProg.compile prog = .ok code)
    (env : CallEnv) (w : WorldState) (gas : Nat) :
    evmExecFrame code env w gas = EvmProg.eval prog env w gas :=
  evmCompile_sound_depth maxCallDepth prog code hComp env w gas

/-! ## 6. Concrete Kernel-Evaluated Non-Vacuity Tooth (`ifNz` + `whileNz` + `callFn` + `TSTORE` + `KECCAK256`) -/

/-- Sample contract exercising `callFn`, `whileNz`, `ifNz`, Cancun EIP-1153 `TSTORE`/`TLOAD`, and
    `KECCAK256`: sums `1 + 2 + 3 = 6` in a `whileNz` subroutine, stores `6` into `TSTORE` key `7`,
    branches via `ifNz`, hashes `"DRGQN5K"` via `eKeccakPacked`, and ABI-returns `(tload(7), hash)`. -/
def sampleSmokeProg : EvmProg :=
  open EvmDsl in
  let sumFn : EvmFn := {
    name := "sum1to3"
    body := seqList [
      setVar 1 (pushNat 3),
      setVar 2 (pushNat 0),
      whileDo (eGt (getVar 1) (pushNat 0)) (seqList [
        setVar 2 (eAdd (getVar 2) (getVar 1)),
        setVar 1 (eSub (getVar 1) (pushNat 1))
      ]),
      tstore (pushNat 7) (getVar 2)
    ]
  }
  { fns := #[sumFn]
    main := seqList [
      .callFn 0,
      ifThenElse (eEq (eTload (pushNat 7)) (pushNat 6))
        (returnWords [eTload (pushNat 7), eKeccakPacked [.ascii "DRGFI"]])
        (revertErr "InvalidProof()")
    ] }

def sampleSmokeCheck (code : ByteArray) : Bool :=
  let env : CallEnv := {
    self := 0x1234#160, caller := 0x5678#160, callvalue := 0#256,
    calldata := ByteArray.empty, timestamp := 1700000000, chainId := 1, isStatic := false
  }
  match evmExecFrame code env WorldState.empty 50000 with
  | .returnOut wOut ret remGas =>
      (wOut.tstorage 0x1234#160 7#256 == 6#256) &&
      (ret.size == 64) &&
      (readWordZeroPad ret 0 == 6#256) &&
      (readWordZeroPad ret 32 == keccak256Word (asciiBytes "DRGFI")) &&
      decide (0 < remGas)
  | _ => false

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1600000 in
/-- Kernel-checked non-vacuity witness: `sampleSmokeProg` compiles cleanly (`.isOk = true`), and
    executing its emitted raw EVM bytecode returns `(6, keccak256("DRGFI"))` with positive gas! -/
theorem tooth_evmCompile_sound_nonvacuous :
    ∃ code : ByteArray,
      EvmProg.compile sampleSmokeProg = .ok code ∧
      sampleSmokeCheck code = true := by
  cases hC : EvmProg.compile sampleSmokeProg with
  | error _ =>
    exfalso
    have hOk : (EvmProg.compile sampleSmokeProg).isOk = true := by decide
    rw [hC] at hOk; cases hOk
  | ok code =>
    refine ⟨code, rfl, ?_⟩
    have hRunOk :
        sampleSmokeCheck (match EvmProg.compile sampleSmokeProg with | .ok c => c | .error _ => ByteArray.empty) = true := by
      decide
    rw [hC] at hRunOk
    exact hRunOk

end Dreggference.Evm

#assert_std_axioms
  Dreggference.Evm.emitStmt_correct
  Dreggference.Evm.evmCompile_sound_depth
  Dreggference.Evm.evmCompile_sound
  Dreggference.Evm.tooth_evmCompile_sound_nonvacuous
