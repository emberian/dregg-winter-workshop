-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.Tactics

/-!
The chain guard `require (eEq eChainId (pushNat c)) err` over `Jaune`. From any state, when the
frame's `CHAINID` differs from the word `PUSH c` pushes, the guard halts with a revert or an
exceptional halt and never falls through. `NativePayment` lifts this to the compiled routers.

`chainWord c` is the word the compiled `PUSH` of `c` pushes; `chainWord_31337` and
`chainWord_11155111` identify it with the `CHAINID` word of those two chains.
-/
namespace Dreggference.Evm.ChainGuard
set_option autoImplicit false
open Dreggference.Evm Dreggference.Evm.EvmDsl Dreggference.Evm.Tactics

theorem chargeGas_stack {c : Nat} {m m' : Jaune.Machine}
    (h : Jaune.Machine.chargeGas c m = .ok m') : m'.stack = m.stack := by
  unfold Jaune.Machine.chargeGas at h
  cases hs : Jaune.safeSub m.gasLeft c with
  | none => rw [hs] at h; cases h
  | some _ => rw [hs] at h; injection h with h; subst h; rfl

theorem strip_withMachine (hidden : Nat) (s : Jaune.Frame.State) (m : Jaune.Machine)
    (top stk : List Jaune.U256) (hm : m.stack = top ++ stk ++ List.replicate hidden 0) :
    (stripHiddenStack hidden (s.withMachine m)).machine.stack = top ++ stk := by
  unfold stripHiddenStack setStateStack
  simp only [Jaune.Frame.State.withMachine, hm, List.length_append, List.length_replicate]
  rw [show top.length + stk.length + hidden - hidden = (top ++ stk).length by simp, List.take_left]

theorem pad_stack (hidden : Nat) (s : Jaune.Frame.State) :
    (padHiddenStack hidden s).machine.stack = s.machine.stack ++ List.replicate hidden 0 := rfl

theorem chainid_step (fns : Array EvmFn) (ctx : Jaune.CallContext) (rank hidden : Nat)
    (stk : List Jaune.U256) :
    EvmHoare fns ctx rank hidden (fun s => s.machine.stack = stk)
      (fun s => s.machine.stack = Jaune.UInt64.toU256 ctx.block.chainId :: stk) IsRevertOrHalt eChainId := by
  intro s hs
  have hDec : primOpToNextOp (.coreOp 0x46) = some (.plain .chainid) := by decide
  simp only [eChainId, evalStmt, evalPrimOp, hDec, runNextOpJaune, Jaune.NextOp.step,
    Jaune.PlainOp.step, Jaune.PlainOp.stepCore, Jaune.PlainOp.family, Jaune.Family.step,
    Jaune.Frame.State.liftMachine, Jaune.WordRow.step, Jaune.WordRow.context]
  by_cases hA : ctx.block.rules.opcodes.chainId = true
  · simp only [hA, ite_true, Jaune.Machine.popWords, bind, Except.bind]
    cases hc : Jaune.Machine.chargeGas Jaune.Gas.base (padHiddenStack hidden s).machine with
    | error e => rcases e with ⟨_, _⟩; simp [Jaune.Step.ofHalt, IsRevertOrHalt]
    | ok m =>
      have hm := chargeGas_stack hc
      simp only [Jaune.Machine.push]
      by_cases hl : m.stack.length < 1024
      · simp only [hl, ite_true, Jaune.Step.ofHalt]
        exact strip_withMachine hidden _ _ [_] stk (by simp [hm, pad_stack, hs])
      · simp [hl, Jaune.Step.ofHalt, IsRevertOrHalt]
  · simp [hA, Jaune.Step.ofHalt, IsRevertOrHalt, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

theorem push_step (fns : Array EvmFn) (ctx : Jaune.CallContext) (rank hidden : Nat)
    (bs : List UInt8) (hLen : 1 ≤ bs.length ∧ bs.length ≤ 32) (stk : List Jaune.U256) :
    EvmHoare fns ctx rank hidden (fun s => s.machine.stack = stk)
      (fun s => s.machine.stack = Jaune.Bytes.toU256 bs :: stk) IsRevertOrHalt (.prim (.pushBytes bs)) := by
  intro s hs
  have hDec : primOpToNextOp (.pushBytes bs) = some (.push bs hLen.2) := by
    simp [primOpToNextOp, hLen]
  have hNe : bs.isEmpty = false := by
    cases bs with
    | nil => simp at hLen
    | cons _ _ => rfl
  simp only [evalStmt, evalPrimOp, hDec, runNextOpJaune, Jaune.NextOp.step, Jaune.Family.step,
    Jaune.Frame.State.liftMachine, Jaune.WordRow.step, Jaune.NextOp.pushRow, hNe]
  simp only [Bool.not_false, Bool.true_or, ite_true, Jaune.Machine.popWords, bind, Except.bind]
  simp only [Bool.false_eq_true, ↓reduceIte]
  cases hc : Jaune.Machine.chargeGas Jaune.Gas.veryLow (padHiddenStack hidden s).machine with
  | error e => rcases e with ⟨_, _⟩; simp [Jaune.Step.ofHalt, IsRevertOrHalt]
  | ok m =>
    have hm := chargeGas_stack hc
    simp only [Jaune.Machine.push]
    by_cases hl : m.stack.length < 1024
    · simp only [hl, ite_true, Jaune.Step.ofHalt]
      exact strip_withMachine hidden _ _ [_] stk (by simp [hm, pad_stack, hs])
    · simp [hl, Jaune.Step.ofHalt, IsRevertOrHalt]

theorem eq_step (fns : Array EvmFn) (ctx : Jaune.CallContext) (rank hidden : Nat)
    (a b : Jaune.U256) (stk : List Jaune.U256) :
    EvmHoare fns ctx rank hidden (fun s => s.machine.stack = a :: b :: stk)
      (fun s => s.machine.stack = Jaune.U256.eqCheck a b :: stk) IsRevertOrHalt (.prim (.coreOp 0x14)) := by
  intro s hs
  have hDec : primOpToNextOp (.coreOp 0x14) = some (.plain .eq) := by decide
  simp only [evalStmt, evalPrimOp, hDec, runNextOpJaune, Jaune.NextOp.step,
    Jaune.PlainOp.step, Jaune.PlainOp.stepCore, Jaune.PlainOp.family, Jaune.Family.step,
    Jaune.Frame.State.liftMachine, Jaune.WordRow.step, Jaune.WordRow.binary]
  simp only [ite_true, Jaune.Machine.popWords, bind, Except.bind, Jaune.Machine.pop, pad_stack, hs,
    List.cons_append, pure, Except.pure]
  cases hc : Jaune.Machine.chargeGas Jaune.Gas.veryLow
      { (padHiddenStack hidden s).machine with stack := stk ++ List.replicate hidden 0 } with
  | error e => rcases e with ⟨_, _⟩; simp [Jaune.Step.ofHalt, IsRevertOrHalt]
  | ok m =>
    have hm := chargeGas_stack hc
    simp only [Jaune.Machine.push]
    by_cases hl : m.stack.length < 1024
    · simp only [hl, ite_true, Jaune.Step.ofHalt]
      exact strip_withMachine hidden _ _ [_] stk (by simp [hm])
    · simp [hl, Jaune.Step.ofHalt, IsRevertOrHalt]

theorem state_chargeGas_stack {c : Nat} {s s' : Jaune.Frame.State}
    (h : Jaune.Frame.State.chargeGas c s = .ok s') : s'.machine.stack = s.machine.stack := by
  unfold Jaune.Frame.State.chargeGas Jaune.Frame.State.liftMachine at h
  cases hm : Jaune.Machine.chargeGas c s.machine with
  | error e => rw [hm] at h; rcases e with ⟨_, _⟩; cases h
  | ok m => rw [hm] at h; injection h with h; subst h; exact chargeGas_stack hm

theorem unless_zero_halts (fns : Array EvmFn) (ctx : Jaune.CallContext) (rank hidden : Nat)
    (errSig : String) (stk : List Jaune.U256) :
    EvmHaltsWhen fns ctx rank hidden (fun s => s.machine.stack = 0 :: stk) IsRevertOrHalt
      (.ifNz .skip (revertErr errSig)) := by
  intro s hs
  simp only [evalStmt, stepGlueIszero, Jaune.PlainOp.stepCore, Jaune.PlainOp.family,
    Jaune.Family.step, Jaune.Frame.State.liftMachine, Jaune.WordRow.step, Jaune.WordRow.unary]
  simp only [ite_true, Jaune.Machine.popWords, bind, Except.bind, Jaune.Machine.pop, pad_stack, hs,
    List.cons_append]
  cases hc : Jaune.Machine.chargeGas Jaune.Gas.veryLow
      { (padHiddenStack hidden s).machine with stack := stk ++ List.replicate hidden 0 } with
  | error e => rcases e with ⟨_, _⟩; simp [IsRevertOrHalt]
  | ok m =>
    have hm := chargeGas_stack hc
    simp only [Jaune.Machine.push]
    by_cases hl : m.stack.length < 1024
    · simp only [hl, ite_true]
      have hOne : Jaune.U256.eqCheck 0 0 = 1 := rfl
      simp only [hOne, stepGluePush2]
      cases hc2 : Jaune.Frame.State.chargeGas Jaune.Gas.veryLow
          ((padHiddenStack hidden s).withMachine { m with stack := 1 :: m.stack }) with
      | error e => rcases e with ⟨_, _⟩; simp [IsRevertOrHalt]
      | ok s1 =>
        have h1 := state_chargeGas_stack hc2
        simp only []
        cases hp : s1.push 0 with
        | error e => rcases e with ⟨_, _⟩; simp [IsRevertOrHalt]
        | ok s2 =>
          have h2 : s2.machine.stack = 0 :: 1 :: m.stack := by
            unfold Jaune.Frame.State.push Jaune.Frame.State.liftMachine Jaune.Machine.push at hp
            by_cases hr : s1.machine.stack.length < 1024
            · simp only [hr, ↓reduceIte] at hp; injection hp with hp; subst hp
              simp [Jaune.Frame.State.withMachine, h1]
            · simp only [hr, ↓reduceIte] at hp; cases hp
          simp only [stepGlueJumpi, Jaune.Frame.State.pop, Jaune.Frame.State.liftMachineValue,
            Jaune.Machine.pop, h2, Jaune.Frame.State.withMachine]
          cases hc3 : Jaune.Frame.State.chargeGas Jaune.Gas.high _ with
          | error e => rcases e with ⟨_, _⟩; simp [IsRevertOrHalt]
          | ok sJi =>
            have hOneNe0 : (1 : Jaune.U256) ≠ 0 := by decide
            simp only [hOneNe0, ↓reduceIte, stepGlueJumpdest]
            cases hJd : Jaune.Frame.State.chargeGas Jaune.Gas.jumpdest sJi with
            | error e => rcases e with ⟨_, _⟩; simp [IsRevertOrHalt]
            | ok sE0 =>
              simp only []
              have hRev := revertErr_halts fns ctx rank hidden errSig (stripHiddenStack hidden sE0) trivial
              cases hEvR : evalStmt fns ctx rank (revertErr errSig) hidden (stripHiddenStack hidden sE0) with
              | cont _ => rw [hEvR] at hRev; exact False.elim hRev
              | halt out => rw [hEvR] at hRev; exact hRev
    · simp [hl, IsRevertOrHalt]

theorem natToBytesBE_go_length : ∀ (k v : Nat) (acc : List UInt8),
    (natToBytesBE.go k v acc).length = k + acc.length
  | 0, _, acc => by simp [natToBytesBE.go]
  | k + 1, v, acc => by
    simp only [natToBytesBE.go, natToBytesBE_go_length k, List.length_cons]; omega

theorem byteWidth_pos : ∀ (fuel n : Nat), 1 ≤ pushWord.byteWidth fuel n
  | 0, _ => by simp [pushWord.byteWidth]
  | fuel + 1, n => by unfold pushWord.byteWidth; split <;> omega

def chainBytes (c : Nat) : List UInt8 :=
  natToBytesBE (Nat.min 32 (pushWord.byteWidth 32 (BitVec.ofNat 256 c).toNat)) (BitVec.ofNat 256 c).toNat

def chainWord (c : Nat) : Jaune.U256 := Jaune.Bytes.toU256 (chainBytes c)

theorem pushNat_chain (c : Nat) (h : (BitVec.ofNat 256 c == 0#256) = false) :
    pushNat c = .prim (.pushBytes (chainBytes c)) ∧
      1 ≤ (chainBytes c).length ∧ (chainBytes c).length ≤ 32 := by
  refine ⟨by simp [pushNat, pushWord, h, chainBytes], ?_⟩
  simp only [chainBytes, natToBytesBE, natToBytesBE_go_length, List.length_nil, Nat.add_zero]
  have := byteWidth_pos 32 (BitVec.ofNat 256 c).toNat
  constructor
  · exact Nat.le_min.mpr ⟨by omega, this⟩
  · exact Nat.min_le_left _ _

theorem chainWord_31337 : chainWord 31337 = Jaune.UInt64.toU256 31337 := by decide
theorem chainWord_11155111 : chainWord 11155111 = Jaune.UInt64.toU256 11155111 := by decide

theorem toU256_inj {x y : UInt64} (h : Jaune.UInt64.toU256 x = Jaune.UInt64.toU256 y) : x = y := by
  unfold Jaune.UInt64.toU256 at h
  injection h with _ h; injection h

/-- When `CHAINID` differs from `chainWord chain`, the chain guard halts from every state. -/
theorem requireChain_halts (fns : Array EvmFn) (ctx : Jaune.CallContext) (rank hidden : Nat)
    (chain : Nat) (errSig : String) (hNz : (BitVec.ofNat 256 chain == 0#256) = false)
    (hNe : Jaune.UInt64.toU256 ctx.block.chainId ≠ chainWord chain) :
    EvmHaltsWhen fns ctx rank hidden (fun _ => True) IsRevertOrHalt
      (require (eEq eChainId (pushNat chain)) errSig) := by
  intro s _
  obtain ⟨hp, hl⟩ := pushNat_chain chain hNz
  have hZero : Jaune.U256.eqCheck (Jaune.UInt64.toU256 ctx.block.chainId) (chainWord chain) = 0 := by
    simp [Jaune.U256.eqCheck, hNe]
  have hCond : EvmHoare fns ctx rank hidden (fun t => t.machine.stack = s.machine.stack)
      (fun t => t.machine.stack = 0 :: s.machine.stack) IsRevertOrHalt
      (eEq eChainId (pushNat chain)) := by
    unfold eEq binOp
    rw [hp]
    exact hoare_seq (push_step fns ctx rank hidden _ hl s.machine.stack)
      (hoare_seq (chainid_step fns ctx rank hidden _)
        (hoare_weaken (fun _ h => h) (fun t h => by rw [h, ← hZero]; rfl) (fun _ h => h)
          (eq_step fns ctx rank hidden _ _ s.machine.stack)))
  exact hoare_seq hCond (unless_zero_halts fns ctx rank hidden errSig s.machine.stack) s rfl

end Dreggference.Evm.ChainGuard
