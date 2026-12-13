-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.Semantics

/-!
# Cancun/Osaka EVM Operational Metatheory (`Dreggference.Evm.SemanticsMetatheory`)

Proves the core Cancun/Osaka metatheorems over `Dreggference.Evm.Semantics` (`#assert_std_axioms`):
- `evmStep_gas_lt`, `evmRunLoop_fuel_irrelevant`, `evmRun_halt`, `evmRun_cont`: strict gas
  monotone decrease on every continuing opcode and fuel-independence of `evmRun`.
- `evmExecFrameDepth_isStatic_preserves_world` & `staticcall_preserves_world_state`: `STATICCALL`
  (`0xfa`) sets `isStatic = true` and provably preserves `(storage, tstorage, balances, logs, code)`
  across arbitrary untrusted callee bytecode at arbitrary call depth.
- `call_revert_atomic_rollback`: any child `CALL` (`0xf1`) that halts via `REVERT` or exception
  restores `(storage, tstorage, balances, logs)` 100% atomically to the pre-call `WorldState`.
- `tx_end_wipes_tstorage`: Cancun EIP-1153 transaction boundary auto-wipes transient storage.
-/

namespace Dreggference.Evm

set_option autoImplicit false

theorem pushWordCap_gas_lt {cap : Nat} {v : Word} {cost : Nat} {cs cs' : CoreState}
    (hPos : 0 < cost) (h : pushWordCap cap v cost cs = some cs') : cs'.gas < cs.gas := by
  unfold pushWordCap at h
  by_cases hOk : (cost ≤ cs.gas && cs.stack.length < cap) = true
  · simp only [hOk, ↓reduceIte, Option.some.injEq] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hOk
    subst h; dsimp only; omega
  · simp [hOk] at h

theorem binPureOp_props {cost : Nat} {f : Word → Word → Word} {w w' : WorldState}
    {cs cs' : CoreState} (hPos : 0 < cost) (h : binPureOp cost f w cs = some (w', cs')) :
    w' = w ∧ cs'.gas < cs.gas := by
  unfold binPureOp at h
  cases hStk : cs.stack with
  | nil => rw [hStk] at h; cases h
  | cons a l1 =>
    cases l1 with
    | nil => rw [hStk] at h; cases h
    | cons b r =>
      rw [hStk] at h; dsimp only at h
      by_cases hG : cost ≤ cs.gas
      · simp only [hG, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩; exact ⟨rfl, by dsimp only; omega⟩
      · simp [hG] at h

theorem unPureOp_props {cost : Nat} {f : Word → Word} {w w' : WorldState}
    {cs cs' : CoreState} (hPos : 0 < cost) (h : unPureOp cost f w cs = some (w', cs')) :
    w' = w ∧ cs'.gas < cs.gas := by
  unfold unPureOp at h
  cases hStk : cs.stack with
  | nil => rw [hStk] at h; cases h
  | cons a r =>
    rw [hStk] at h; dsimp only at h
    by_cases hG : cost ≤ cs.gas
    · simp only [hG, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; exact ⟨rfl, by dsimp only; omega⟩
    · simp [hG] at h

theorem execMessageCall_gas_lt {subExec : Option SubCallFn} {isStaticCall : Bool}
    {gasArg addrW val aOff aSz rOff rSz : Word} {rest : List Word}
    {env : CallEnv} {w w' : WorldState} {cs cs' : CoreState}
    (h : execMessageCall subExec isStaticCall gasArg addrW val aOff aSz rOff rSz rest env w cs =
      some (w', cs')) :
    cs'.gas < cs.gas := by
  unfold execMessageCall at h
  dsimp only at h
  have hCap : ∀ n, Nat.min gasArg.toNat (eip150GasCap n) ≤ n := fun n => by
    have : eip150GasCap n ≤ n := by unfold eip150GasCap; omega
    exact Nat.le_trans (Nat.min_le_right _ _) this
  by_cases hHasVal : (!isStaticCall && (val != 0#256)) = true
  · simp only [hHasVal, Bool.true_and, ↓reduceIte] at h
    by_cases hSt : env.isStatic = true
    · simp [hSt] at h
    · simp only [hSt, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hG : cs.gas < 100 + 9000 + (expandMem2 cs.activeWords aOff.toNat aSz.toNat rOff.toNat rSz.toNat).2
      · simp only [hG, ↓reduceIte] at h; cases h
      · simp only [hG, ↓reduceIte] at h
        have hFwd := hCap (cs.gas - (100 + 9000 + (expandMem2 cs.activeWords aOff.toNat aSz.toNat rOff.toNat rSz.toNat).2))
        split at h
        · split at h
          · next _ _ childRem _ =>
            have hMin : Nat.min childRem (Nat.min gasArg.toNat (eip150GasCap (cs.gas - (100 + 9000 + (expandMem2 cs.activeWords aOff.toNat aSz.toNat rOff.toNat rSz.toNat).2))) + 2300) ≤
              Nat.min gasArg.toNat (eip150GasCap (cs.gas - (100 + 9000 + (expandMem2 cs.activeWords aOff.toNat aSz.toNat rOff.toNat rSz.toNat).2))) + 2300 := Nat.min_le_right _ _
            simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; dsimp only; omega
          · next _ childRem _ =>
            have hMin : Nat.min childRem (Nat.min gasArg.toNat (eip150GasCap (cs.gas - (100 + 9000 + (expandMem2 cs.activeWords aOff.toNat aSz.toNat rOff.toNat rSz.toNat).2))) + 2300) ≤
              Nat.min gasArg.toNat (eip150GasCap (cs.gas - (100 + 9000 + (expandMem2 cs.activeWords aOff.toNat aSz.toNat rOff.toNat rSz.toNat).2))) + 2300 := Nat.min_le_right _ _
            simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; dsimp only; omega
          · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; dsimp only; omega
        · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; dsimp only; omega
  · simp only [hHasVal, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hG : cs.gas < 100 + 0 + (expandMem2 cs.activeWords aOff.toNat aSz.toNat rOff.toNat rSz.toNat).2
    · simp only [hG, ↓reduceIte] at h; cases h
    · simp only [hG, ↓reduceIte] at h
      have hFwd := hCap (cs.gas - (100 + 0 + (expandMem2 cs.activeWords aOff.toNat aSz.toNat rOff.toNat rSz.toNat).2))
      split at h
      · split at h
        · next _ _ childRem _ =>
          have hMin : Nat.min childRem (Nat.min gasArg.toNat (eip150GasCap (cs.gas - (100 + 0 + (expandMem2 cs.activeWords aOff.toNat aSz.toNat rOff.toNat rSz.toNat).2))) + 0) ≤
            Nat.min gasArg.toNat (eip150GasCap (cs.gas - (100 + 0 + (expandMem2 cs.activeWords aOff.toNat aSz.toNat rOff.toNat rSz.toNat).2))) + 0 := Nat.min_le_right _ _
          simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; dsimp only; omega
        · next _ childRem _ =>
          have hMin : Nat.min childRem (Nat.min gasArg.toNat (eip150GasCap (cs.gas - (100 + 0 + (expandMem2 cs.activeWords aOff.toNat aSz.toNat rOff.toNat rSz.toNat).2))) + 0) ≤
            Nat.min gasArg.toNat (eip150GasCap (cs.gas - (100 + 0 + (expandMem2 cs.activeWords aOff.toNat aSz.toNat rOff.toNat rSz.toNat).2))) + 0 := Nat.min_le_right _ _
          simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; dsimp only; omega
        · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; dsimp only; omega
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; dsimp only; omega

private theorem execMessageCall_preserves_world_when_static
    {subExec : Option SubCallFn}
    (hSub : ∀ fn, subExec = some fn →
      ∀ c e w0 g w1 ret rem, e.isStatic = true → fn c e w0 g = .returnOut w1 ret rem → w1 = w0)
    {isStaticCall : Bool} {gasArg addrW val aOff aSz rOff rSz : Word} {rest : List Word}
    {env : CallEnv} {w w' : WorldState} {cs cs' : CoreState}
    (hStatic : env.isStatic = true ∨ isStaticCall = true)
    (h : execMessageCall subExec isStaticCall gasArg addrW val aOff aSz rOff rSz rest env w cs =
      some (w', cs')) :
    w' = w := by
  unfold execMessageCall at h
  dsimp only at h
  have hNoVal : (!isStaticCall && (val != 0#256)) = false := by
    rcases hStatic with hEnv | hIs
    · by_cases hv : (!isStaticCall && (val != 0#256)) = true
      · simp [hv, hEnv] at h
      · exact Bool.eq_false_iff.mpr hv
    · simp [hIs]
  have hEffZero : (if isStaticCall then 0#256 else val) = 0#256 := by
    cases isStaticCall with
    | true => rfl
    | false =>
      simp only [Bool.not_false, Bool.true_and, bne_eq_false_iff_eq] at hNoVal
      exact hNoVal
  simp only [hNoVal, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hEffZero] at h
  by_cases hG : cs.gas < 100 + 0 + (expandMem2 cs.activeWords aOff.toNat aSz.toNat rOff.toNat rSz.toNat).2
  · simp only [hG, ↓reduceIte] at h; cases h
  · simp only [hG, ↓reduceIte] at h
    have hTrans : w.transferEth env.self (wordToAddr addrW) 0#256 = some w := rfl
    rw [hTrans] at h
    cases subExec with
    | none => simp only [Option.some.injEq, Prod.mk.injEq] at h; exact h.1.symm
    | some fn =>
      dsimp only at h
      have hChildStatic : (env.isStatic || isStaticCall) = true := by
        rcases hStatic with st1 | st2
        · simp [st1]
        · simp [st2]
      cases hChild : fn (w.code (wordToAddr addrW)) _ w _ with
      | returnOut wChild ret childRem =>
        rw [hChild] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.1]; exact hSub fn rfl _ _ w _ wChild ret childRem hChildStatic hChild
      | revertOut _ _ =>
        rw [hChild] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h; exact h.1.symm
      | trap =>
        rw [hChild] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h; exact h.1.symm

theorem execCoreOpcode_props {subExec : Option SubCallFn} {cap : Nat} {op : UInt8}
    {env : CallEnv} {w w' : WorldState} {cs cs' : CoreState}
    (h : execCoreOpcode subExec cap op env w cs = some (w', cs')) :
    cs'.gas < cs.gas ∧
    ((∀ fn, subExec = some fn →
        ∀ c e w0 g w1 ret rem, e.isStatic = true → fn c e w0 g = .returnOut w1 ret rem → w1 = w0) →
      env.isStatic = true → w' = w) := by
  rcases cs with ⟨stk, mem, aw, gas, rd⟩
  unfold execCoreOpcode at h
  dsimp only at h ⊢
  by_cases hDup : (0x80 ≤ op && op ≤ 0x8f) = true
  · simp only [hDup, ↓reduceIte] at h
    cases hIdx : stk[(op - 0x80).toNat]? with
    | none => rw [hIdx] at h; cases h
    | some v =>
      rw [hIdx, Option.map_eq_some_iff] at h
      obtain ⟨c1, hp, hEq⟩ := h
      injection hEq with hw hc; subst hw; subst hc
      exact ⟨pushWordCap_gas_lt (by decide) hp, fun _ _ => rfl⟩
  simp only [hDup, Bool.false_eq_true, ↓reduceIte] at h
  by_cases hSwap : (0x90 ≤ op && op ≤ 0x9f) = true
  · simp only [hSwap, ↓reduceIte] at h
    by_cases hG : 3 ≤ gas
    · simp only [hG, ↓reduceIte, Option.map_eq_some_iff] at h
      obtain ⟨_, _, hEq⟩ := h
      injection hEq with hw hc; subst hw; subst hc
      exact ⟨by dsimp only; omega, fun _ _ => rfl⟩
    · simp [hG] at h
  simp only [hSwap, Bool.false_eq_true, ↓reduceIte] at h
  by_cases hLog : (0xa0 ≤ op && op ≤ 0xa4) = true
  · simp only [hLog, ↓reduceIte] at h
    by_cases hSt : env.isStatic = true; · simp [hSt] at h
    simp only [hSt, Bool.false_eq_true, ↓reduceIte] at h
    cases stk with | nil => cases h | cons _ l1 => cases l1 with | nil => cases h | cons _ _ =>
    dsimp only at h; split at h; · cases h
    split at h; · cases h
    injection h with hEq; have hc := congrArg Prod.snd hEq; subst hc
    exact ⟨by dsimp only; omega, fun _ hs => absurd hs hSt⟩
  simp only [hLog, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  all_goals try (cases h; done)
  all_goals try (have hp := binPureOp_props (by decide) h; exact ⟨hp.2, fun _ _ => hp.1⟩)
  all_goals try (have hp := unPureOp_props (by decide) h; exact ⟨hp.2, fun _ _ => hp.1⟩)
  all_goals try (
    rw [Option.map_eq_some_iff] at h
    obtain ⟨c1, hp, hEq⟩ := h; injection hEq with hw hc; subst hw; subst hc
    exact ⟨pushWordCap_gas_lt (by decide) hp, fun _ _ => rfl⟩)
  · cases stk with | nil => cases h | cons _ l1 => cases l1 with | nil => cases h | cons _ _ =>
    dsimp only at h; split at h
    · injection h with hEq; injection hEq with hw hc; subst hw; subst hc; exact ⟨by dsimp only; omega, fun _ _ => rfl⟩
    · cases h
  · cases stk with | nil => cases h | cons _ l1 => cases l1 with | nil => cases h | cons _ l2 => cases l2 with | nil => cases h | cons _ _ =>
    dsimp only at h; split at h
    · injection h with hEq; injection hEq with hw hc; subst hw; subst hc; exact ⟨by dsimp only; omega, fun _ _ => rfl⟩
    · cases h
  · cases stk with | nil => cases h | cons _ l1 => cases l1 with | nil => cases h | cons _ l2 => cases l2 with | nil => cases h | cons _ _ =>
    dsimp only at h; split at h; · cases h
    split at h
    · injection h with hEq; injection hEq with hw hc; subst hw; subst hc; exact ⟨by dsimp only; omega, fun _ _ => rfl⟩
    · cases h
  · cases stk with | nil => cases h | cons _ _ =>
    dsimp only at h; split at h
    · injection h with hEq; injection hEq with hw hc; subst hw; subst hc; exact ⟨by dsimp only; omega, fun _ _ => rfl⟩
    · cases h
  · cases stk with | nil => cases h | cons _ _ =>
    dsimp only at h; split at h
    · injection h with hEq; injection hEq with hw hc; subst hw; subst hc; exact ⟨by dsimp only; omega, fun _ _ => rfl⟩
    · cases h
  · cases stk with | nil => cases h | cons _ l1 => cases l1 with | nil => cases h | cons _ _ =>
    dsimp only at h; split at h
    · injection h with hEq; injection hEq with hw hc; subst hw; subst hc; exact ⟨by dsimp only; omega, fun _ _ => rfl⟩
    · cases h
  · cases stk with | nil => cases h | cons _ l1 => cases l1 with | nil => cases h | cons _ _ =>
    dsimp only at h; split at h
    · injection h with hEq; injection hEq with hw hc; subst hw; subst hc; exact ⟨by dsimp only; omega, fun _ _ => rfl⟩
    · cases h
  · by_cases hSt : env.isStatic = true; · simp [hSt] at h
    simp only [hSt, Bool.false_eq_true, ↓reduceIte] at h
    cases stk with | nil => cases h | cons a l1 => cases l1 with | nil => cases h | cons b _ =>
    dsimp only at h
    let scost := if w.storage env.self a == b then 100 else if w.storage env.self a == 0#256 then 20000 else 2900
    have hPos : 0 < scost := by
      dsimp only [scost]; split
      · decide
      · split <;> decide
    by_cases hG : scost ≤ gas
    · simp only [scost, hG, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩; exact ⟨by dsimp only; omega, fun _ hs => absurd hs hSt⟩
    · simp only [scost, hG, ↓reduceIte] at h; cases h
  · by_cases hOk : (2 ≤ gas && stk.length < cap) = true
    · simp only [hOk, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hOk
      rcases h with ⟨rfl, rfl⟩; exact ⟨by dsimp only; omega, fun _ _ => rfl⟩
    · simp [hOk] at h
  · by_cases hSt : env.isStatic = true; · simp [hSt] at h
    simp only [hSt, Bool.false_eq_true, ↓reduceIte] at h
    cases stk with | nil => cases h | cons _ l1 => cases l1 with | nil => cases h | cons _ _ =>
    dsimp only at h; split at h
    · injection h with hEq; have hc := congrArg Prod.snd hEq; subst hc; exact ⟨by dsimp only; omega, fun _ hs => absurd hs hSt⟩
    · cases h
  · cases stk with | nil => cases h | cons _ l1 => cases l1 with | nil => cases h | cons _ l2 => cases l2 with | nil => cases h | cons _ _ =>
    dsimp only at h; split at h
    · injection h with hEq; injection hEq with hw hc; subst hw; subst hc; exact ⟨by dsimp only; omega, fun _ _ => rfl⟩
    · cases h
  · rcases stk with _ | ⟨g1, _ | ⟨g2, _ | ⟨g3, _ | ⟨g4, _ | ⟨g5, _ | ⟨g6, _ | ⟨g7, _⟩⟩⟩⟩⟩⟩⟩
    all_goals try (cases h; done)
    exact ⟨execMessageCall_gas_lt h, fun hSub hs => execMessageCall_preserves_world_when_static hSub (Or.inl hs) h⟩
  · rcases stk with _ | ⟨g1, _ | ⟨g2, _ | ⟨g3, _ | ⟨g4, _ | ⟨g5, _ | ⟨g6, _⟩⟩⟩⟩⟩⟩
    all_goals try (cases h; done)
    exact ⟨execMessageCall_gas_lt h, fun hSub _ => execMessageCall_preserves_world_when_static hSub (Or.inr rfl) h⟩

theorem evmStep_gas_lt {subExec : Option SubCallFn} {code : ByteArray} {jd : Array Bool}
    {env : CallEnv} {w w' : WorldState} {ms ms' : MachineState}
    (h : evmStep subExec code jd env w ms = .cont w' ms') :
    ms'.core.gas < ms.core.gas := by
  rcases ms with ⟨pc, ⟨stk, mem, aw, gas, rd⟩⟩
  unfold evmStep at h; dsimp only at h ⊢
  by_cases hPush : (0x60 ≤ readByteZeroPad code pc && readByteZeroPad code pc ≤ 0x7f) = true
  · simp only [hPush, ↓reduceIte] at h
    cases hp : pushWordCap maxStackDepth _ 3 _ with
    | none => rw [hp] at h; cases h
    | some c1 => rw [hp] at h; injection h with _ hMs; subst hMs; exact pushWordCap_gas_lt (by decide) hp
  simp only [hPush, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h00 : (readByteZeroPad code pc == 0x00) = true; · simp [h00] at h
  simp only [h00, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h38 : (readByteZeroPad code pc == 0x38) = true
  · simp only [h38, ↓reduceIte] at h
    cases hp : pushWordCap maxStackDepth _ 2 _ with
    | none => rw [hp] at h; cases h
    | some c1 => rw [hp] at h; injection h with _ hMs; subst hMs; exact pushWordCap_gas_lt (by decide) hp
  simp only [h38, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h39 : (readByteZeroPad code pc == 0x39) = true
  · simp only [h39, ↓reduceIte] at h
    cases stk with | nil => cases h | cons _ l1 => cases l1 with | nil => cases h | cons _ l2 => cases l2 with | nil => cases h | cons _ _ =>
    dsimp only at h; split at h
    · injection h with _ hMs; subst hMs; dsimp only; omega
    · cases h
  simp only [h39, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h56 : (readByteZeroPad code pc == 0x56) = true
  · simp only [h56, ↓reduceIte] at h
    cases stk with | nil => cases h | cons d _ =>
    dsimp only at h
    by_cases hOk : (8 ≤ gas && isValidJumpDest jd d.toNat) = true
    · simp only [hOk, ↓reduceIte] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hOk
      injection h with _ hMs; subst hMs; dsimp only; omega
    · simp [hOk] at h
  simp only [h56, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h57 : (readByteZeroPad code pc == 0x57) = true
  · simp only [h57, ↓reduceIte] at h
    cases stk with | nil => cases h | cons _ l1 => cases l1 with | nil => cases h | cons _ _ =>
    dsimp only at h; split at h
    · split at h
      · split at h
        · injection h with _ hMs; subst hMs; dsimp only; omega
        · cases h
      · injection h with _ hMs; subst hMs; dsimp only; omega
    · cases h
  simp only [h57, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h58 : (readByteZeroPad code pc == 0x58) = true
  · simp only [h58, ↓reduceIte] at h
    cases hp : pushWordCap maxStackDepth _ 2 _ with
    | none => rw [hp] at h; cases h
    | some c1 => rw [hp] at h; injection h with _ hMs; subst hMs; exact pushWordCap_gas_lt (by decide) hp
  simp only [h58, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h5b : (readByteZeroPad code pc == 0x5b) = true
  · simp only [h5b, ↓reduceIte] at h
    split at h
    · injection h with _ hMs; subst hMs; dsimp only; omega
    · cases h
  simp only [h5b, Bool.false_eq_true, ↓reduceIte] at h
  by_cases hf3 : (readByteZeroPad code pc == 0xf3) = true
  · simp only [hf3, ↓reduceIte] at h
    cases stk with | nil => cases h | cons _ l1 => cases l1 with | nil => cases h | cons _ _ =>
    dsimp only at h; split at h <;> cases h
  simp only [hf3, Bool.false_eq_true, ↓reduceIte] at h
  by_cases hfd : (readByteZeroPad code pc == 0xfd) = true
  · simp only [hfd, ↓reduceIte] at h
    cases stk with | nil => cases h | cons _ l1 => cases l1 with | nil => cases h | cons _ _ =>
    dsimp only at h; split at h <;> cases h
  simp only [hfd, Bool.false_eq_true, ↓reduceIte] at h
  by_cases hfe : (readByteZeroPad code pc == 0xfe) = true; · simp [hfe] at h
  simp only [hfe, Bool.false_eq_true, ↓reduceIte] at h
  cases hc : execCoreOpcode subExec maxStackDepth (readByteZeroPad code pc) env w _ with
  | none => rw [hc] at h; cases h
  | some pair =>
    rw [hc] at h; obtain ⟨w1, c1⟩ := pair
    injection h with hW hMs; subst hW; subst hMs
    exact (execCoreOpcode_props hc).1

theorem evmRunLoop_fuel_irrelevant (subExec : Option SubCallFn) (code : ByteArray) (jd : Array Bool)
    (env : CallEnv) :
    ∀ (f1 f2 : Nat) (w : WorldState) (ms : MachineState),
      ms.core.gas < f1 → ms.core.gas < f2 →
      evmRunLoop subExec code jd env w ms f1 = evmRunLoop subExec code jd env w ms f2
  | 0, _, _, _, h1, _ => absurd h1 (Nat.not_lt_zero _)
  | _, 0, _, _, _, h2 => absurd h2 (Nat.not_lt_zero _)
  | f1 + 1, f2 + 1, w, ms, h1, h2 => by
    unfold evmRunLoop
    cases hs : evmStep subExec code jd env w ms with
    | halt _ => rfl
    | cont w' ms' =>
      have hLt := evmStep_gas_lt hs
      exact evmRunLoop_fuel_irrelevant subExec code jd env f1 f2 w' ms' (by omega) (by omega)

theorem evmRun_halt {subExec : Option SubCallFn} {code : ByteArray} {jd : Array Bool}
    {env : CallEnv} {w : WorldState} {ms : MachineState} {res : FrameResult}
    (h : evmStep subExec code jd env w ms = .halt res) :
    evmRun subExec code jd env w ms = res := by
  unfold evmRun evmRunLoop; rw [h]

theorem evmRun_cont {subExec : Option SubCallFn} {code : ByteArray} {jd : Array Bool}
    {env : CallEnv} {w w' : WorldState} {ms ms' : MachineState}
    (h : evmStep subExec code jd env w ms = .cont w' ms') :
    evmRun subExec code jd env w ms = evmRun subExec code jd env w' ms' := by
  have hStep : evmRun subExec code jd env w ms = evmRunLoop subExec code jd env w' ms' ms.core.gas := by
    show (match evmStep subExec code jd env w ms with
      | .halt res => res
      | .cont w1 m1 => evmRunLoop subExec code jd env w1 m1 ms.core.gas) = _
    rw [h]
  rw [hStep]
  unfold evmRun
  exact evmRunLoop_fuel_irrelevant subExec code jd env ms.core.gas (ms'.core.gas + 1) w' ms'
    (evmStep_gas_lt h) (by omega)

private theorem evmStep_preserves_world_when_static
    {subExec : Option SubCallFn}
    (hSub : ∀ fn, subExec = some fn →
      ∀ c e w0 g w1 ret rem, e.isStatic = true → fn c e w0 g = .returnOut w1 ret rem → w1 = w0)
    {code : ByteArray} {jd : Array Bool} {env : CallEnv} {w : WorldState} {ms : MachineState}
    (hStatic : env.isStatic = true) :
    (∀ w' ms', evmStep subExec code jd env w ms = .cont w' ms' → w' = w) ∧
    (∀ wOut ret rem, evmStep subExec code jd env w ms = .halt (.returnOut wOut ret rem) → wOut = w) := by
  rcases ms with ⟨pc, ⟨stk, mem, aw, gas, rd⟩⟩
  unfold evmStep; dsimp only
  by_cases hPush : (0x60 ≤ readByteZeroPad code pc && readByteZeroPad code pc ≤ 0x7f) = true
  · simp only [hPush, ↓reduceIte]; cases pushWordCap maxStackDepth _ 3 _ <;> simp
  simp only [hPush, Bool.false_eq_true, ↓reduceIte]
  by_cases h00 : (readByteZeroPad code pc == 0x00) = true; · simp [h00]
  simp only [h00, Bool.false_eq_true, ↓reduceIte]
  by_cases h38 : (readByteZeroPad code pc == 0x38) = true
  · simp only [h38, ↓reduceIte]; cases pushWordCap maxStackDepth _ 2 _ <;> simp
  simp only [h38, Bool.false_eq_true, ↓reduceIte]
  by_cases h39 : (readByteZeroPad code pc == 0x39) = true
  · simp only [h39, ↓reduceIte]
    cases stk with | nil => simp | cons _ l1 => cases l1 with | nil => simp | cons _ l2 => cases l2 with | nil => simp | cons _ _ =>
    dsimp only; split <;> simp
  simp only [h39, Bool.false_eq_true, ↓reduceIte]
  by_cases h56 : (readByteZeroPad code pc == 0x56) = true
  · simp only [h56, ↓reduceIte]; cases stk with | nil => simp | cons _ _ => dsimp only; split <;> simp
  simp only [h56, Bool.false_eq_true, ↓reduceIte]
  by_cases h57 : (readByteZeroPad code pc == 0x57) = true
  · simp only [h57, ↓reduceIte]
    cases stk with | nil => simp | cons _ l1 => cases l1 with | nil => simp | cons _ _ =>
    dsimp only; split
    · split
      · split <;> simp
      · simp
    · simp
  simp only [h57, Bool.false_eq_true, ↓reduceIte]
  by_cases h58 : (readByteZeroPad code pc == 0x58) = true
  · simp only [h58, ↓reduceIte]; cases pushWordCap maxStackDepth _ 2 _ <;> simp
  simp only [h58, Bool.false_eq_true, ↓reduceIte]
  by_cases h5b : (readByteZeroPad code pc == 0x5b) = true
  · simp only [h5b, ↓reduceIte]; split <;> simp
  simp only [h5b, Bool.false_eq_true, ↓reduceIte]
  by_cases hf3 : (readByteZeroPad code pc == 0xf3) = true
  · simp only [hf3, ↓reduceIte]
    cases stk with | nil => simp | cons _ l1 => cases l1 with | nil => simp | cons _ _ =>
    dsimp only; split <;> simp
  simp only [hf3, Bool.false_eq_true, ↓reduceIte]
  by_cases hfd : (readByteZeroPad code pc == 0xfd) = true
  · simp only [hfd, ↓reduceIte]
    cases stk with | nil => simp | cons _ l1 => cases l1 with | nil => simp | cons _ _ =>
    dsimp only; split <;> simp
  simp only [hfd, Bool.false_eq_true, ↓reduceIte]
  by_cases hfe : (readByteZeroPad code pc == 0xfe) = true; · simp [hfe]
  simp only [hfe, Bool.false_eq_true, ↓reduceIte]
  cases hc : execCoreOpcode subExec maxStackDepth (readByteZeroPad code pc) env w _ with
  | none => simp
  | some pair =>
    obtain ⟨w1, c1⟩ := pair
    have hw := (execCoreOpcode_props hc).2 hSub hStatic
    subst hw; simp

private theorem evmRunLoop_preserves_world_when_static
    {subExec : Option SubCallFn}
    (hSub : ∀ fn, subExec = some fn →
      ∀ c e w0 g w1 ret rem, e.isStatic = true → fn c e w0 g = .returnOut w1 ret rem → w1 = w0)
    (code : ByteArray) (jd : Array Bool) (env : CallEnv) (hStatic : env.isStatic = true) :
    ∀ (fuel : Nat) (w wOut : WorldState) (ms : MachineState) (ret : ByteArray) (rem : Nat),
      evmRunLoop subExec code jd env w ms fuel = .returnOut wOut ret rem → wOut = w
  | 0, _, _, _, _, _, h => by cases h
  | fuel + 1, w, wOut, ms, ret, rem, h => by
    unfold evmRunLoop at h
    have ⟨hCont, hHalt⟩ := evmStep_preserves_world_when_static hSub (code := code) (jd := jd) (w := w) (ms := ms) hStatic
    cases hs : evmStep subExec code jd env w ms with
    | halt res =>
      rw [hs] at h; subst h; exact hHalt wOut ret rem hs
    | cont w' ms' =>
      rw [hs] at h
      have hw := hCont w' ms' hs; subst hw
      exact evmRunLoop_preserves_world_when_static hSub code jd env hStatic fuel w' wOut ms' ret rem h

theorem evmExecFrameDepth_isStatic_preserves_world :
    ∀ (depth : Nat) (code : ByteArray) (env : CallEnv) (w wOut : WorldState)
      (gas : Nat) (ret : ByteArray) (rem : Nat),
      env.isStatic = true →
      evmExecFrameDepth depth code env w gas = .returnOut wOut ret rem →
      wOut = w
  | 0, code, env, w, wOut, _, ret, rem, hStatic, hExec => by
    unfold evmExecFrameDepth evmRun at hExec
    exact evmRunLoop_preserves_world_when_static (fun _ h => by cases h)
      code (scanJumpDests code) env hStatic _ w wOut _ ret rem hExec
  | d + 1, code, env, w, wOut, _, ret, rem, hStatic, hExec => by
    unfold evmExecFrameDepth evmRun at hExec
    refine evmRunLoop_preserves_world_when_static ?_ code (scanJumpDests code) env hStatic _ w wOut _ ret rem hExec
    intro fn hSome c e w0 g w1 r1 rem1 heStatic hFn
    injection hSome with hEq; subst hEq
    exact evmExecFrameDepth_isStatic_preserves_world d c e w0 w1 g r1 rem1 heStatic hFn

theorem staticcall_preserves_world_state (depth : Nat)
    (gasArg addrW aOff aSz rOff rSz : Word) (rest : List Word)
    (env : CallEnv) (w w' : WorldState) (cs cs' : CoreState)
    (h : execCoreOpcode (some (evmExecFrameDepth depth)) maxStackDepth 0xfa env w
      { cs with stack := gasArg :: addrW :: aOff :: aSz :: rOff :: rSz :: rest } = some (w', cs')) :
    w'.storage = w.storage ∧
    w'.tstorage = w.tstorage ∧
    w'.balances = w.balances ∧
    w'.logs = w.logs ∧
    w' = w := by
  have hSub : ∀ fn, some (evmExecFrameDepth depth) = some fn →
      ∀ c e w0 g w1 ret rem, e.isStatic = true → fn c e w0 g = .returnOut w1 ret rem → w1 = w0 := by
    intro fn hEq; injection hEq with hFn; subst hFn
    intro c e w0 g w1 ret rem heStatic hExec
    exact evmExecFrameDepth_isStatic_preserves_world depth c e w0 w1 g ret rem heStatic hExec
  unfold execCoreOpcode at h; dsimp only at h
  have hw : w' = w := execMessageCall_preserves_world_when_static hSub (Or.inr rfl) h
  subst hw
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem call_revert_atomic_rollback (subFn : SubCallFn)
    (gasArg addrW val aOff aSz rOff rSz : Word) (rest : List Word)
    (env : CallEnv) (w wTransferred w' : WorldState) (cs cs' : CoreState)
    (hTrans : w.transferEth env.self (wordToAddr addrW) val = some wTransferred)
    (hChildFail :
      let hasVal := !false && (val != 0#256)
      let valGas := if hasVal then 9000 else 0
      let baseGas := 100 + valGas + (expandMem2 cs.activeWords aOff.toNat aSz.toNat rOff.toNat rSz.toNat).2
      let remAfterBase := cs.gas - baseGas
      let fwd := Nat.min gasArg.toNat (eip150GasCap remAfterBase)
      let stipend := if hasVal then 2300 else 0
      let childEnv : CallEnv := {
        self := wordToAddr addrW, caller := env.self, callvalue := val,
        calldata := ByteArray.mk (readSliceZeroPad cs.mem aOff.toNat aSz.toNat).toArray,
        timestamp := env.timestamp, chainId := env.chainId, isStatic := env.isStatic
      }
      ∀ wChild ret rem,
        subFn (wTransferred.code (wordToAddr addrW)) childEnv wTransferred (fwd + stipend) ≠
          .returnOut wChild ret rem)
    (hExec : execMessageCall (some subFn) false gasArg addrW val aOff aSz rOff rSz rest env w cs =
      some (w', cs')) :
    w' = w ∧ cs'.stack = 0#256 :: rest := by
  unfold execMessageCall at hExec
  dsimp only at hExec hChildFail
  by_cases hTrap : ((!false && (val != 0#256)) && env.isStatic) = true
  · simp only [hTrap, ↓reduceIte] at hExec; cases hExec
  · simp only [hTrap, Bool.false_eq_true, ↓reduceIte] at hExec
    by_cases hG : cs.gas < 100 + (if (!false && (val != 0#256)) = true then 9000 else 0) +
        (expandMem2 cs.activeWords aOff.toNat aSz.toNat rOff.toNat rSz.toNat).2
    · simp only [hG, ↓reduceIte] at hExec; cases hExec
    · simp only [hG, ↓reduceIte, hTrans, Bool.or_false] at hExec
      split at hExec
      · next wChild ret childRem hRet =>
        exact absurd hRet (hChildFail wChild ret childRem)
      · simp only [Option.some.injEq, Prod.mk.injEq] at hExec
        rcases hExec with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
      · simp only [Option.some.injEq, Prod.mk.injEq] at hExec
        rcases hExec with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩

theorem tx_end_wipes_tstorage (code : ByteArray) (env : CallEnv) (preWorld : WorldState)
    (gas : Nat) (addr : Addr) (key : Word) :
    (evmExecTx code env preWorld gas).1.tstorage addr key = 0#256 := by
  unfold evmExecTx; dsimp only
  cases evmExecFrame code env preWorld.wipeTransient gas <;> rfl

end Dreggference.Evm

#assert_std_axioms
  Dreggference.Evm.evmStep_gas_lt
  Dreggference.Evm.evmRunLoop_fuel_irrelevant
  Dreggference.Evm.evmRun_halt
  Dreggference.Evm.evmRun_cont
  Dreggference.Evm.evmExecFrameDepth_isStatic_preserves_world
  Dreggference.Evm.staticcall_preserves_world_state
  Dreggference.Evm.call_revert_atomic_rollback
  Dreggference.Evm.tx_end_wipes_tstorage
