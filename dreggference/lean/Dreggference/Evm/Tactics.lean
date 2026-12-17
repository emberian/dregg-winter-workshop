-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.CompileSound
import Dreggference.Evm.Elab

/-!
# Compositional Hoare Logic, Frame Preservation & Proof Tactics (`Dreggference.Evm.Tactics`)

Provides a compositional verification toolkit directly over the structured IR (`evalStmt`) and
bridged via `evmCompile_sound_jaune` to `emberian/jaune`'s EEST-verified `Jaune.Frame.run` &
`Jaune.settle`:

1. **Compositional Hoare / WP Specification Calculus (`EvmHoare`, `EvmHaltsWhen`):**
   - Structural rules `hoare_skip`, `hoare_seq`, `hoare_ifNz`, `hoare_whileNz`, `hoare_halt`,
     `hoare_callFn`, `hoare_weaken` plus `hoare_to_jaune_run` lifting to compiled bytecode.
     `hoare_whileNz` needs an invariant, `hoare_callFn` a triple for the callee's body at the
     callee's rank; `evm_step` and `evm_vcgen` try neither. Conditional, loop and call VCs include
     the glue and its exceptional exits. For loops and calls, `hoare_whileNz_on` and `hoare_callFn_on`
     discharge them, for assertions on stack, memory and world (`OnStackMemWorld`) and an `R` that
     allows every exceptional halt, such as `IsExceptionalHalt`.
   - For such assertions also `hoare_push_on`, and `hoare_machine_on` for an instruction that acts on
     the machine alone; `runNextOpJaune_word`, `_shuffle` and `_memory` say that one does.
   - `requireNonPayable_halts_on_value` and `requireTMutexZero_halts_when_locked`
     prove `IsRevertOrHalt`. Exact selector bytes require the stronger
     `IsRevertWithSelectorOrOog` predicate and a separate proof.
2. **Exact `Jaune` World / Storage / Transient-Storage Frame Preservation:**
   - `EvmWorldPure`: proves neither persistent storage, balances, code, nor EIP-1153 transient
     storage is modified (either on `.cont` or on `.halt`).
   - `EvmStoragePure`: proves persistent `world.state` is preserved (even across `TSTORE`).
   - `EvmTStoragePure`: proves EIP-1153 `world.transientStorage` is preserved (even across `SSTORE`).
   - Verified reflection checkers (`stmtWorldPure_sound`, `stmtStoragePure_sound`,
     `stmtTStoragePure_sound`) plus `jaune_run_worldPure` lifting straight to `Jaune.Frame.run`.
3. **Lean 4 Proof Tactics (`evm_step`, `evm_vcgen`, `evm_frame`):**
   - `evm_step`: applies one structural Hoare / frame / `evalStmt` stepping rule.
   - `evm_vcgen`: handles guard prefixes, precondition-preserving sequences and branch VCs.
   - `evm_frame`: automatically discharges `EvmWorldPure` / `EvmStoragePure` / `EvmTStoragePure`
     (and lifted `Jaune.Frame.run` purity) goals over arbitrarily nested contract ASTs.
-/

namespace Dreggference.Evm.Tactics

set_option autoImplicit false

open Dreggference.Evm
open Dreggference.Evm.EvmDsl

/-! ## 1. Compositional Hoare & Termination Specifications Over `evalStmt` -/

/-- Total-exit / continuation Hoare triple for `evalStmt`:
    from any state `s` satisfying `P s`, either `stmt` falls through to `s'` satisfying `Q s'`,
    or it halts/reverts/faults with `out` satisfying `R out`. -/
def EvmHoare (fns : Array EvmFn) (ctx : Jaune.CallContext) (rank hidden : Nat)
    (P Q : Jaune.Frame.State → Prop) (R : Except Jaune.Fault Jaune.Frame.Exit → Prop)
    (stmt : EvmStmt) : Prop :=
  ∀ s : Jaune.Frame.State, P s →
    match evalStmt fns ctx rank stmt hidden s with
    | .cont s' => Q s'
    | .halt out => R out

/-- Unconditional halt/revert guard specification: from any state `s` satisfying `P s`,
    `stmt` MUST halt with some `out` satisfying `R out` (never falling through!). -/
def EvmHaltsWhen (fns : Array EvmFn) (ctx : Jaune.CallContext) (rank hidden : Nat)
    (P : Jaune.Frame.State → Prop) (R : Except Jaune.Fault Jaune.Frame.Exit → Prop)
    (stmt : EvmStmt) : Prop :=
  EvmHoare fns ctx rank hidden P (fun _ => False) R stmt

theorem hoare_weaken {fns ctx rank hidden P P' Q Q' R R' stmt}
    (hP : ∀ s, P' s → P s) (hQ : ∀ s, Q s → Q' s) (hR : ∀ o, R o → R' o)
    (h : EvmHoare fns ctx rank hidden P Q R stmt) :
    EvmHoare fns ctx rank hidden P' Q' R' stmt := by
  intro s hs
  have h1 := h s (hP s hs)
  cases hEv : evalStmt fns ctx rank stmt hidden s with
  | cont s' => rw [hEv] at h1; exact hQ s' h1
  | halt out => rw [hEv] at h1; exact hR out h1

theorem hoare_skip {fns ctx rank hidden P Q R} (hPQ : ∀ s, P s → Q s) :
    EvmHoare fns ctx rank hidden P Q R .skip := by
  intro s hs; unfold evalStmt; exact hPQ s hs

theorem hoare_seq {fns ctx rank hidden P M Q R s1 s2}
    (h1 : EvmHoare fns ctx rank hidden P M R s1)
    (h2 : EvmHoare fns ctx rank hidden M Q R s2) :
    EvmHoare fns ctx rank hidden P Q R (.seq s1 s2) := by
  intro s hs
  unfold evalStmt
  have hm := h1 s hs
  cases hEv1 : evalStmt fns ctx rank s1 hidden s with
  | halt out => rw [hEv1] at hm; exact hm
  | cont sMid => rw [hEv1] at hm; exact h2 sMid hm

/-- If `s1` unconditionally halts under `P` with exit predicate `R`, then `seq s1 s2` ALSO
    unconditionally halts under `P` with `R` regardless of `s2` (short-circuiting guard law!). -/
theorem haltsWhen_seq_left {fns ctx rank hidden P R s1} (s2 : EvmStmt)
    (h1 : EvmHaltsWhen fns ctx rank hidden P R s1) :
    EvmHaltsWhen fns ctx rank hidden P R (.seq s1 s2) :=
  hoare_seq h1 (fun _ hf => False.elim hf)

theorem hoare_halt {fns ctx rank hidden P Q R hop}
    (h : ∀ s, P s → R (evalHaltOp hidden hop ctx s)) :
    EvmHoare fns ctx rank hidden P Q R (.halt hop) := by
  intro s hs; unfold evalStmt; exact h s hs

theorem hoare_ifNz {fns ctx rank hidden P Q R t e}
    (hHalt : ∀ s, P s →
      match stepGlueIszero ctx (padHiddenStack hidden s) with
      | .error ex => R (.ok ex)
      | .ok sIz =>
        match stepGluePush2 sIz 0 with
        | .error ex => R (.ok ex)
        | .ok sP2 =>
          match stepGlueJumpi sP2 with
          | .error ex => R (.ok ex)
          | .ok (izCond, sJi) =>
            if izCond = 0 then
              match evalStmt fns ctx rank t hidden (stripHiddenStack hidden sJi) with
              | .halt res => R res
              | .cont sThen =>
                match stepGluePush2 (padHiddenStack hidden sThen) 0 with
                | .error ex => R (.ok ex)
                | .ok sJp2 =>
                  match stepGlueJump sJp2 with
                  | .error ex => R (.ok ex)
                  | .ok sJmp =>
                    match stepGlueJumpdest sJmp with
                    | .error ex => R (.ok ex)
                    | .ok sJoin => Q (stripHiddenStack hidden sJoin)
            else
              match stepGlueJumpdest sJi with
              | .error ex => R (.ok ex)
              | .ok sE0 =>
                match evalStmt fns ctx rank e hidden (stripHiddenStack hidden sE0) with
                | .halt res => R res
                | .cont sE1 =>
                  match stepGlueJumpdest (padHiddenStack hidden sE1) with
                  | .error ex => R (.ok ex)
                  | .ok sJoin => Q (stripHiddenStack hidden sJoin)) :
    EvmHoare fns ctx rank hidden P Q R (.ifNz t e) := by
  intro s hs
  have hh := hHalt s hs
  unfold evalStmt
  cases h1 : stepGlueIszero ctx (padHiddenStack hidden s) with
  | error ex => rw [h1] at hh; exact hh
  | ok sIz =>
    rw [h1] at hh; dsimp only at hh ⊢
    cases h2 : stepGluePush2 sIz 0 with
    | error ex => rw [h2] at hh; exact hh
    | ok sP2 =>
      rw [h2] at hh; dsimp only at hh ⊢
      cases h3 : stepGlueJumpi sP2 with
      | error ex => rw [h3] at hh; exact hh
      | ok pair =>
        rcases pair with ⟨izCond, sJi⟩
        rw [h3] at hh; dsimp only at hh ⊢
        by_cases hz : izCond = 0
        · simp only [hz, ↓reduceIte] at hh ⊢
          cases ht : evalStmt fns ctx rank t hidden (stripHiddenStack hidden sJi) with
          | halt res => rw [ht] at hh; exact hh
          | cont sThen =>
            rw [ht] at hh; dsimp only at hh ⊢
            cases h4 : stepGluePush2 (padHiddenStack hidden sThen) 0 with
            | error ex => rw [h4] at hh; exact hh
            | ok sJp2 =>
              rw [h4] at hh; dsimp only at hh ⊢
              cases h5 : stepGlueJump sJp2 with
              | error ex => rw [h5] at hh; exact hh
              | ok sJmp =>
                rw [h5] at hh; dsimp only at hh ⊢
                cases h6 : stepGlueJumpdest sJmp <;> rw [h6] at hh <;> exact hh
        · simp only [hz, ↓reduceIte] at hh ⊢
          cases h4 : stepGlueJumpdest sJi with
          | error ex => rw [h4] at hh; exact hh
          | ok sE0 =>
            rw [h4] at hh; dsimp only at hh ⊢
            cases he : evalStmt fns ctx rank e hidden (stripHiddenStack hidden sE0) with
            | halt res => rw [he] at hh; exact hh
            | cont sE1 =>
              rw [he] at hh; dsimp only at hh ⊢
              cases h5 : stepGlueJumpdest (padHiddenStack hidden sE1) <;> rw [h5] at hh <;> exact hh

/-- Loop rule with invariant `I`, which holds before the `JUMPDEST` of every pass. The condition goes
    from `C` to `J` and the body from `B` to `K`; `hEnter`, `hBranch` and `hBack` are the glue between
    them. `R` need not allow the out-of-fuel fault of `evalWhileLoop`: the `JUMPDEST` at the head of
    every pass costs 1 gas (`stepGlueJumpdest_gasMeasure`), nothing else in a pass raises `gasMeasure`
    (`evalStmt_gasMeasure_le` for the condition and the body), and the fuel is `gasMeasure + 1`. -/
theorem hoare_whileNz {fns ctx rank hidden I C J B K Q R c b}
    (hEnter : ∀ s, I s →
      match stepGlueJumpdest (padHiddenStack hidden s) with
      | .error ex => R (.ok ex)
      | .ok sJd => C (stripHiddenStack hidden sJd))
    (hCond : EvmHoare fns ctx rank hidden C J R c)
    (hBranch : ∀ s, J s →
      match stepGlueIszero ctx (padHiddenStack hidden s) with
      | .error ex => R (.ok ex)
      | .ok sIz =>
        match stepGluePush2 sIz 0 with
        | .error ex => R (.ok ex)
        | .ok sP2 =>
          match stepGlueJumpi sP2 with
          | .error ex => R (.ok ex)
          | .ok (izCond, sJi) =>
            if izCond = 0 then B (stripHiddenStack hidden sJi)
            else
              match stepGlueJumpdest sJi with
              | .error ex => R (.ok ex)
              | .ok sExit => Q (stripHiddenStack hidden sExit))
    (hBody : EvmHoare fns ctx rank hidden B K R b)
    (hBack : ∀ s, K s →
      match stepGluePush2 (padHiddenStack hidden s) 0 with
      | .error ex => R (.ok ex)
      | .ok sP2 =>
        match stepGlueJump sP2 with
        | .error ex => R (.ok ex)
        | .ok sBack => I (stripHiddenStack hidden sBack)) :
    EvmHoare fns ctx rank hidden I Q R (.whileNz c b) := by
  intro s hs
  unfold evalStmt
  have hFuel : s.machine.gasMeasure < s.machine.gasMeasure + 1 := Nat.lt_succ_self _
  generalize s.machine.gasMeasure + 1 = fuel at hFuel ⊢
  induction fuel generalizing s with
  | zero => exact absurd hFuel (Nat.not_lt_zero _)
  | succ fuel ih =>
    unfold evalWhileLoop
    have h := hEnter s hs
    cases h1 : stepGlueJumpdest (padHiddenStack hidden s) with
    | error ex => rw [h1] at h; exact h
    | ok sJd =>
      rw [h1] at h; dsimp only at h ⊢
      have g1 := stepGlueJumpdest_gasMeasure h1
      have h := hCond _ h
      cases h2 : evalStmt fns ctx rank c hidden (stripHiddenStack hidden sJd) with
      | halt res => rw [h2] at h; exact h
      | cont sCond =>
        rw [h2] at h; dsimp only at h ⊢
        have g2 := evalStmt_gasMeasure_le _ _ _ _ _ _ _ h2
        have h := hBranch _ h
        cases h3 : stepGlueIszero ctx (padHiddenStack hidden sCond) with
        | error ex => rw [h3] at h; exact h
        | ok sIz =>
          rw [h3] at h; dsimp only at h ⊢
          have g3 := stepGlueIszero_gasMeasure h3
          cases h4 : stepGluePush2 sIz 0 with
          | error ex => rw [h4] at h; exact h
          | ok sP2 =>
            rw [h4] at h; dsimp only at h ⊢
            have g4 := stepGluePush2_gasMeasure h4
            cases h5 : stepGlueJumpi sP2 with
            | error ex => rw [h5] at h; exact h
            | ok pair =>
              rcases pair with ⟨izCond, sJi⟩
              rw [h5] at h; dsimp only at h ⊢
              have g5 := stepGlueJumpi_gasMeasure h5
              by_cases hz : izCond = 0
              · simp only [hz, ↓reduceIte] at h ⊢
                have h := hBody _ h
                cases h6 : evalStmt fns ctx rank b hidden (stripHiddenStack hidden sJi) with
                | halt res => rw [h6] at h; exact h
                | cont sAfter =>
                  rw [h6] at h; dsimp only at h ⊢
                  have g6 := evalStmt_gasMeasure_le _ _ _ _ _ _ _ h6
                  have h := hBack _ h
                  cases h7 : stepGluePush2 (padHiddenStack hidden sAfter) 0 with
                  | error ex => rw [h7] at h; exact h
                  | ok sBp2 =>
                    rw [h7] at h; dsimp only at h ⊢
                    have g7 := stepGluePush2_gasMeasure h7
                    cases h8 : stepGlueJump sBp2 with
                    | error ex => rw [h8] at h; exact h
                    | ok sBack =>
                      rw [h8] at h; dsimp only at h ⊢
                      have g8 := stepGlueJump_gasMeasure h8
                      refine ih _ h ?_
                      simp only [padHiddenStack_gasMeasure, stripHiddenStack_gasMeasure] at *
                      omega
              · simp only [hz, ↓reduceIte] at h ⊢
                cases h6 : stepGlueJumpdest sJi <;> rw [h6] at h <;> exact h

/-- Call rule. The callee's body runs at its own rank `idx` from an empty stack. Hidden below it are
    the caller's own `hidden` items, the return address and the caller's stack, all as zeros; their
    number is the depth of the callee's triple. The caller's stack comes back from the caller's state
    `s`. `B` and `K` depend on `s`, the depth on the length of its stack: to use one specification of a
    callee at several call sites, prove it at the depth of each, or at every depth. -/
theorem hoare_callFn {fns ctx rank hidden P Q R idx fn} {B K : Jaune.Frame.State → Jaune.Frame.State → Prop}
    (hRank : idx < rank) (hFn : fns[idx]? = some fn)
    (hEnter : ∀ s, P s →
      match stepGluePush2 (padHiddenStack hidden s) 0 with
      | .error ex => R (.ok ex)
      | .ok s1 =>
        match stepGluePush2 s1 0 with
        | .error ex => R (.ok ex)
        | .ok s2 =>
          match stepGlueJump s2 with
          | .error ex => R (.ok ex)
          | .ok s3 =>
            match stepGlueJumpdest s3 with
            | .error ex => R (.ok ex)
            | .ok s4 => B s (setStateStack s4 []))
    (hBody : ∀ s, P s →
      EvmHoare fns ctx idx (hidden + 1 + s.machine.stack.length) (B s) (K s) R fn.body)
    (hReturn : ∀ s sRet, P s → K s sRet →
      match stepGlueJump (padHiddenStack (hidden + 1 + s.machine.stack.length) sRet) with
      | .error ex => R (.ok ex)
      | .ok s5 =>
        match stepGlueJumpdest s5 with
        | .error ex => R (.ok ex)
        | .ok s6 => Q (setStateStack s6 s.machine.stack)) :
    EvmHoare fns ctx rank hidden P Q R (.callFn idx) := by
  intro s hs
  cases rank with
  | zero => exact absurd hRank (Nat.not_lt_zero _)
  | succ r =>
    unfold evalStmt
    simp only [hRank, ↓reduceIte, hFn]
    have h := hEnter s hs
    cases h1 : stepGluePush2 (padHiddenStack hidden s) 0 with
    | error ex => rw [h1] at h; exact h
    | ok s1 =>
      rw [h1] at h; dsimp only at h ⊢
      cases h2 : stepGluePush2 s1 0 with
      | error ex => rw [h2] at h; exact h
      | ok s2 =>
        rw [h2] at h; dsimp only at h ⊢
        cases h3 : stepGlueJump s2 with
        | error ex => rw [h3] at h; exact h
        | ok s3 =>
          rw [h3] at h; dsimp only at h ⊢
          cases h4 : stepGlueJumpdest s3 with
          | error ex => rw [h4] at h; exact h
          | ok s4 =>
            rw [h4] at h; dsimp only at h ⊢
            have h := hBody s hs _ h
            cases h5 : evalStmt fns ctx idx fn.body (hidden + 1 + s.machine.stack.length)
                (setStateStack s4 []) with
            | halt res => rw [h5] at h; exact h
            | cont sRet =>
              rw [h5] at h; dsimp only at h ⊢
              have h := hReturn s sRet hs h
              cases h6 : stepGlueJump (padHiddenStack (hidden + 1 + s.machine.stack.length) sRet) with
              | error ex => rw [h6] at h; exact h
              | ok s5 =>
                rw [h6] at h; dsimp only at h ⊢
                cases h7 : stepGlueJumpdest s5 <;> rw [h7] at h <;> exact h

/-! ### The same rules on stack, memory and world

The glue keeps the memory and the world, its effect on the stack is known, and it can fail only by an
exceptional halt. So for assertions on these three, and an `R` that allows every exceptional halt
(`hR`), nothing is left to prove about it. -/

/-- The assertion `A` on the stack, the memory and the world of a state. -/
def OnStackMemWorld (A : List Jaune.U256 → Jaune.Memory → Jaune.World → Prop)
    (s : Jaune.Frame.State) : Prop :=
  A s.machine.stack s.machine.memory s.world

/-- `x` is an exceptional halt, or a state with the stack `st` and the memory and world of `s`. -/
private def GlueTo (s : Jaune.Frame.State) (st : List Jaune.U256) :
    Except Jaune.Frame.Exit Jaune.Frame.State → Prop
  | .error e => ∃ r s', e = .halted r s'
  | .ok t => t.machine.stack = st ∧ t.machine.memory = s.machine.memory ∧ t.world = s.world

private theorem glue_gas (s : Jaune.Frame.State) (n : Nat) : match s.chargeGas n with
    | .error _ => True
    | .ok t => GlueTo s s.machine.stack (.ok t) := by
  unfold Jaune.Frame.State.chargeGas Jaune.Frame.State.liftMachine Jaune.Machine.chargeGas
  cases Jaune.safeSub s.machine.gasLeft n <;> first | trivial | exact ⟨rfl, rfl, rfl⟩

private theorem glue_jumpdest (s : Jaune.Frame.State) :
    GlueTo s s.machine.stack (stepGlueJumpdest s) := by
  unfold stepGlueJumpdest
  have h := glue_gas s Jaune.Gas.jumpdest
  cases hc : s.chargeGas Jaune.Gas.jumpdest <;> rw [hc] at h
  · exact ⟨_, _, rfl⟩
  · exact h

private theorem glue_push2 (s : Jaune.Frame.State) (w : Jaune.U256) :
    GlueTo s (w :: s.machine.stack) (stepGluePush2 s w) := by
  unfold stepGluePush2
  have h := glue_gas s Jaune.Gas.veryLow
  cases hc : s.chargeGas Jaune.Gas.veryLow with
  | error _ => exact ⟨_, _, rfl⟩
  | ok t =>
    rw [hc] at h; obtain ⟨h1, h2, h3⟩ := h
    dsimp only
    unfold Jaune.Frame.State.push Jaune.Frame.State.liftMachine Jaune.Machine.push
    by_cases hl : t.machine.stack.length < 1024
    · simp only [hl, ↓reduceIte]; exact ⟨congrArg (w :: ·) h1, h2, h3⟩
    · simp only [hl, ↓reduceIte]; exact ⟨_, _, rfl⟩

private theorem glue_jump {s : Jaune.Frame.State} {x : Jaune.U256} {st : List Jaune.U256}
    (hs : s.machine.stack = x :: st) : GlueTo s st (stepGlueJump s) := by
  unfold stepGlueJump Jaune.Frame.State.pop Jaune.Frame.State.liftMachineValue Jaune.Machine.pop
  rw [hs]; dsimp only
  have h := glue_gas (s.withMachine { s.machine with stack := st }) Jaune.Gas.mid
  cases hc : (s.withMachine { s.machine with stack := st }).chargeGas Jaune.Gas.mid <;> rw [hc] at h
  · exact ⟨_, _, rfl⟩
  · exact h

private theorem glue_jumpi {s : Jaune.Frame.State} {x y : Jaune.U256} {st : List Jaune.U256}
    (hs : s.machine.stack = x :: y :: st) : match stepGlueJumpi s with
    | .error e => GlueTo s st (.error e)
    | .ok (z, t) => z = y ∧ GlueTo s st (.ok t) := by
  unfold stepGlueJumpi Jaune.Frame.State.pop Jaune.Frame.State.liftMachineValue Jaune.Machine.pop
  rw [hs]; dsimp only [Jaune.Frame.State.withMachine]
  have h := glue_gas (s.withMachine { s.machine with stack := st }) Jaune.Gas.high
  dsimp only [Jaune.Frame.State.withMachine] at h
  split
  · rename_i he; split at he <;> cases he; exact ⟨_, _, rfl⟩
  · rename_i he; split at he <;> cases he
    rename_i hc; rw [hc] at h; exact ⟨rfl, h⟩

private theorem glue_iszero {ctx : Jaune.CallContext} {s : Jaune.Frame.State} {x : Jaune.U256}
    {st : List Jaune.U256} (hs : s.machine.stack = x :: st) :
    GlueTo s (x.eqCheck 0 :: st) (stepGlueIszero ctx s) := by
  unfold stepGlueIszero Jaune.PlainOp.stepCore Jaune.PlainOp.family Jaune.Family.step
  dsimp only [Jaune.Frame.State.liftMachine]
  cases hm : (Jaune.WordRow.unary (Jaune.U256.eqCheck · 0) Jaune.Gas.veryLow).step
      ctx.block.rules.opcodes ⟨0, ctx⟩ s.machine with
  | error _ => exact ⟨_, _, rfl⟩
  | ok m =>
    obtain ⟨-, a, t, h1, -, h2, h3, -⟩ := Jaune.WordRow.step_ok hm
    rw [hs] at h1; cases h1
    exact ⟨h2, h3, rfl⟩

private theorem glue_strip {h : Nat} {s t : Jaune.Frame.State} {st : List Jaune.U256}
    {A : List Jaune.U256 → Jaune.Memory → Jaune.World → Prop}
    (g : GlueTo (padHiddenStack h s) (st ++ List.replicate h 0) (.ok t))
    (hA : A st s.machine.memory s.world) : OnStackMemWorld A (stripHiddenStack h t) := by
  obtain ⟨h1, h2, h3⟩ := g
  show A (t.machine.stack.take (t.machine.stack.length - h)) t.machine.memory t.world
  rw [h1, h2, h3, List.length_append, List.length_replicate, Nat.add_sub_cancel, List.take_left]
  exact hA

private theorem GlueTo.trans {s t : Jaune.Frame.State} {st st' : List Jaune.U256}
    {x : Except Jaune.Frame.Exit Jaune.Frame.State} (h : GlueTo s st (.ok t)) (h' : GlueTo t st' x) :
    GlueTo s st' x := by
  cases x with
  | error _ => exact h'
  | ok _ => exact ⟨h'.1, h'.2.1.trans h.2.1, h'.2.2.trans h.2.2⟩

/-- `hoare_whileNz` for assertions on stack, memory and world, with no premises on the glue if `R` allows
    every exceptional halt (`hR`). The condition leaves a word `x` on the stack below which `B` holds if
    `x ≠ 0`, for the body, and `Q` if `x = 0`, at the exit. -/
theorem hoare_whileNz_on {fns ctx rank hidden I B Q R c b} (hR : ∀ r s, R (.ok (.halted r s)))
    (hCond : EvmHoare fns ctx rank hidden (OnStackMemWorld I)
      (OnStackMemWorld fun st m w => ∃ x st', st = x :: st' ∧
      (x ≠ 0 → B st' m w) ∧ (x = 0 → Q st' m w)) R c)
    (hBody : EvmHoare fns ctx rank hidden (OnStackMemWorld B) (OnStackMemWorld I) R b) :
    EvmHoare fns ctx rank hidden (OnStackMemWorld I) (OnStackMemWorld Q) R (.whileNz c b) := by
  refine hoare_whileNz (fun s hs => ?_) hCond (fun s hs => ?_) hBody fun s hs => ?_
  · have g := glue_jumpdest (padHiddenStack hidden s)
    cases h : stepGlueJumpdest (padHiddenStack hidden s) <;> rw [h] at g
    · obtain ⟨_, _, rfl⟩ := g; exact hR _ _
    · exact glue_strip g hs
  · obtain ⟨x, st, hst, hB, hQ⟩ := hs
    have g1 := glue_iszero (ctx := ctx) (s := padHiddenStack hidden s) (x := x)
      (st := st ++ List.replicate hidden 0)
      (by show s.machine.stack ++ List.replicate hidden 0 = _; rw [hst]; rfl)
    cases h1 : stepGlueIszero ctx (padHiddenStack hidden s) with
    | error _ => rw [h1] at g1; obtain ⟨_, _, rfl⟩ := g1; exact hR _ _
    | ok s1 =>
      rw [h1] at g1
      have g2 := glue_push2 s1 0
      rw [g1.1] at g2
      dsimp only
      cases h2 : stepGluePush2 s1 0 with
      | error _ => rw [h2] at g2; obtain ⟨_, _, rfl⟩ := g2; exact hR _ _
      | ok s2 =>
        rw [h2] at g2
        have g3 := glue_jumpi g2.1
        dsimp only
        cases h3 : stepGlueJumpi s2 with
        | error _ => rw [h3] at g3; obtain ⟨_, _, rfl⟩ := g3; exact hR _ _
        | ok p =>
          obtain ⟨z, s3⟩ := p
          rw [h3] at g3
          obtain ⟨rfl, g3⟩ := g3
          have g := (g1.trans g2).trans g3
          dsimp only
          by_cases hx : x = 0
          · subst hx
            rw [ite_eq_right (by decide)]
            have g4 := glue_jumpdest s3
            rw [g3.1] at g4
            cases h4 : stepGlueJumpdest s3 with
            | error _ => rw [h4] at g4; obtain ⟨_, _, rfl⟩ := g4; exact hR _ _
            | ok s4 => rw [h4] at g4; exact glue_strip (g.trans g4) (hQ rfl)
          · rw [ite_eq_left (by simp [Jaune.U256.eqCheck, hx])]
            exact glue_strip g (hB hx)
  · have g1 := glue_push2 (padHiddenStack hidden s) 0
    cases h1 : stepGluePush2 (padHiddenStack hidden s) 0 with
    | error _ => rw [h1] at g1; obtain ⟨_, _, rfl⟩ := g1; exact hR _ _
    | ok s1 =>
      rw [h1] at g1
      have g2 := glue_jump g1.1
      dsimp only
      cases h2 : stepGlueJump s1 with
      | error _ => rw [h2] at g2; obtain ⟨_, _, rfl⟩ := g2; exact hR _ _
      | ok s2 => rw [h2] at g2; exact glue_strip (g1.trans g2) hs

/-- `hoare_callFn` for assertions on stack, memory and world, with no premises on the glue if `R` allows
    every exceptional halt (`hR`). The callee starts from an empty stack and
    the caller's memory and world. What it proves of them at its end holds for the caller, with the
    caller's own stack. -/
theorem hoare_callFn_on {fns ctx rank hidden P Q R idx fn} (hR : ∀ r s, R (.ok (.halted r s)))
    (hRank : idx < rank) (hFn : fns[idx]? = some fn)
    (hBody : ∀ s, P s → EvmHoare fns ctx idx (hidden + 1 + s.machine.stack.length)
      (OnStackMemWorld fun st m w => st = [] ∧ m = s.machine.memory ∧ w = s.world)
      (OnStackMemWorld fun _ m w => Q s.machine.stack m w) R fn.body) :
    EvmHoare fns ctx rank hidden P (OnStackMemWorld Q) R (.callFn idx) := by
  refine hoare_callFn hRank hFn (fun s hs => ?_) hBody fun s sRet _ hK => ?_
  · have g1 := glue_push2 (padHiddenStack hidden s) 0
    cases h1 : stepGluePush2 (padHiddenStack hidden s) 0 with
    | error _ => rw [h1] at g1; obtain ⟨_, _, rfl⟩ := g1; exact hR _ _
    | ok s1 =>
      rw [h1] at g1
      have g2 := glue_push2 s1 0
      dsimp only
      cases h2 : stepGluePush2 s1 0 with
      | error _ => rw [h2] at g2; obtain ⟨_, _, rfl⟩ := g2; exact hR _ _
      | ok s2 =>
        rw [h2] at g2
        have g3 := glue_jump g2.1
        dsimp only
        cases h3 : stepGlueJump s2 with
        | error _ => rw [h3] at g3; obtain ⟨_, _, rfl⟩ := g3; exact hR _ _
        | ok s3 =>
          rw [h3] at g3
          have g4 := glue_jumpdest s3
          dsimp only
          cases h4 : stepGlueJumpdest s3 with
          | error _ => rw [h4] at g4; obtain ⟨_, _, rfl⟩ := g4; exact hR _ _
          | ok s4 =>
            rw [h4] at g4
            have g := ((g1.trans g2).trans g3).trans g4
            exact ⟨rfl, g.2⟩
  · obtain ⟨x, st, hst⟩ : ∃ x st,
        (padHiddenStack (hidden + 1 + s.machine.stack.length) sRet).machine.stack = x :: st :=
      List.exists_cons_of_length_pos (by simp [padHiddenStack, setStateStack]; omega)
    have g1 := glue_jump hst
    cases h1 : stepGlueJump (padHiddenStack (hidden + 1 + s.machine.stack.length) sRet) with
    | error _ => rw [h1] at g1; obtain ⟨_, _, rfl⟩ := g1; exact hR _ _
    | ok s1 =>
      rw [h1] at g1
      have g2 := glue_jumpdest s1
      dsimp only
      cases h2 : stepGlueJumpdest s1 with
      | error _ => rw [h2] at g2; obtain ⟨_, _, rfl⟩ := g2; exact hR _ _
      | ok s2 =>
        rw [h2] at g2
        have g := g1.trans g2
        show Q s.machine.stack s2.machine.memory s2.world
        rw [g.2.1, g.2.2]; exact hK

/-- One instruction that acts on the machine alone (`hn`), by `step`, for assertions on stack, memory and
    world. `h` is about a step that succeeds, with the `hidden` items still on the stack; `R` must allow
    every exceptional halt (`hR`). -/
theorem hoare_machine_on {fns : Array EvmFn} {ctx : Jaune.CallContext} {rank hidden : Nat} {R}
    {p : PrimOp} {n : Jaune.NextOp} {A B : List Jaune.U256 → Jaune.Memory → Jaune.World → Prop}
    {step : Jaune.Machine → Except (Jaune.ExceptionalHalt × Jaune.Machine) Jaune.Machine}
    (hR : ∀ r s, R (.ok (.halted r s))) (hp : primOpToNextOp p = some n)
    (hn : ∀ t : Jaune.Frame.State, runNextOpJaune ctx t n = match t.liftMachine step with
      | .error e => .halt (.ok (.halted e.1 e.2)) | .ok t' => .cont t')
    (h : ∀ st (m m' : Jaune.Machine) w, A st m.memory w → m.stack = st ++ List.replicate hidden 0 →
      step m = .ok m' →
      ∃ st', m'.stack = st' ++ List.replicate hidden 0 ∧ B st' m'.memory w) :
    EvmHoare fns ctx rank hidden (OnStackMemWorld A) (OnStackMemWorld B) R (.prim p) := by
  intro s hs
  unfold evalStmt evalPrimOp
  simp only [hp, hn, Jaune.Frame.State.liftMachine]
  cases hm : step (padHiddenStack hidden s).machine with
  | error e => exact hR _ _
  | ok m =>
    obtain ⟨st, h1, h2⟩ := h s.machine.stack (padHiddenStack hidden s).machine m s.world hs rfl hm
    show B (m.stack.take (m.stack.length - hidden)) m.memory s.world
    rw [h1, List.length_append, List.length_replicate, Nat.add_sub_cancel, List.take_left]
    exact h2

/-- Unfolds a `.plain` instruction whose family is known by `hf` to its row's step. -/
local macro "plain_family " hf:term : tactic => `(tactic| (
  simp only [runNextOpJaune, Jaune.NextOp.step, Jaune.PlainOp.step, Jaune.PlainOp.stepCore, $hf:term,
    Jaune.Family.step, Jaune.Step.ofHalt]
  cases Jaune.Frame.State.liftMachine _ _ <;> rfl))

/-- A `.plain` instruction of the word family acts on the machine alone, by its row's `step`: the premise
    `hn` of `hoare_machine_on`. -/
theorem runNextOpJaune_word {ctx : Jaune.CallContext} {po : Jaune.PlainOp} {row : Jaune.WordRow}
    (hf : po.family = .word row) (t : Jaune.Frame.State) : runNextOpJaune ctx t (.plain po) =
      match t.liftMachine (row.step ctx.block.rules.opcodes ⟨0, ctx⟩) with
      | .error e => .halt (.ok (.halted e.1 e.2)) | .ok t' => .cont t' := by
  plain_family hf

/-- The same for the shuffle family, `DUP` and `SWAP`. -/
theorem runNextOpJaune_shuffle {ctx : Jaune.CallContext} {po : Jaune.PlainOp} {row : Jaune.ShuffleRow}
    (hf : po.family = .shuffle row) (t : Jaune.Frame.State) : runNextOpJaune ctx t (.plain po) =
      match t.liftMachine (row.step ctx.block.rules.opcodes) with
      | .error e => .halt (.ok (.halted e.1 e.2)) | .ok t' => .cont t' := by
  plain_family hf

/-- The same for the memory family, such as `MLOAD` and `MSTORE`. -/
theorem runNextOpJaune_memory {ctx : Jaune.CallContext} {po : Jaune.PlainOp} {row : Jaune.MemoryRow}
    (hf : po.family = .memory row) (t : Jaune.Frame.State) : runNextOpJaune ctx t (.plain po) =
      match t.liftMachine (row.step ctx.block.rules.opcodes ctx) with
      | .error e => .halt (.ok (.halted e.1 e.2)) | .ok t' => .cont t' := by
  plain_family hf

/-- `PUSH`: the word goes on the stack, memory and world stay. `R` must allow every exceptional halt
    (`hR`). -/
theorem hoare_push_on {fns : Array EvmFn} {ctx : Jaune.CallContext} {rank hidden : Nat} {R}
    {p : PrimOp} {bs : List UInt8} {hl} {A B : List Jaune.U256 → Jaune.Memory → Jaune.World → Prop}
    (hR : ∀ r s, R (.ok (.halted r s))) (hp : primOpToNextOp p = some (.push bs hl))
    (h : ∀ st m w, A st m w → B (Jaune.Bytes.toU256 bs :: st) m w) :
    EvmHoare fns ctx rank hidden (OnStackMemWorld A) (OnStackMemWorld B) R (.prim p) := by
  refine hoare_machine_on (step := (Jaune.NextOp.pushRow bs).step ctx.block.rules.opcodes ⟨0, ctx⟩) hR hp
    (fun t => ?_) fun st m m' w hA hs hm => ?_
  · simp only [runNextOpJaune, Jaune.NextOp.step, Jaune.Family.step, Jaune.Step.ofHalt]
    cases Jaune.Frame.State.liftMachine _ t <;> rfl
  · obtain ⟨-, a, r, h1, -, h2, h3, -⟩ := Jaune.WordRow.step_ok hm
    rw [hs] at h1; cases h1
    exact ⟨_ :: st, h2, by rw [h3]; exact h _ _ _ hA⟩

/-- **Bridge Theorem (`hoare_to_jaune_run`):**
    Lifts ANY `EvmHoare` specification proved on `prog.main` directly to **real compiled bytecode
    executing inside `Jaune.Frame.run`** via `evmCompile_sound_jaune_exit`! -/
theorem hoare_to_jaune_run {prog : EvmProg} {code : ByteArray}
    (hComp : prog.compile = .ok code)
    {ctx : Jaune.CallContext} (hCode : ctx.code = code)
    {P Q : Jaune.Frame.State → Prop} {R : Except Jaune.Fault Jaune.Frame.Exit → Prop}
    (hR_obs : ∀ e₁ e₂, ExitObsEq e₁ e₂ → R e₂ → R e₁)
    (hQ_stop : ∀ s', Q s' → R (.ok (.finished [] s')))
    (hHoare : EvmHoare prog.fns ctx prog.fns.size 0 P Q R prog.main)
    (s : Jaune.Frame.State) (hEmpty : s.machine.stack = []) (hP : P s) :
    R (Jaune.Frame.run ⟨0, ctx, s⟩) := by
  have hObs := evmCompile_sound_jaune_exit prog code hComp ctx hCode s hEmpty
  have hSpec := hHoare s hP
  apply hR_obs _ _ hObs
  unfold EvmProg.eval
  cases hEv : evalStmt prog.fns ctx prog.fns.size prog.main 0 s with
  | halt out => rw [hEv] at hSpec; exact hSpec
  | cont s' => rw [hEv] at hSpec; exact hQ_stop s' hSpec

/-! ## 2. World, Persistent-Storage, and Transient-Storage Frame Preservation -/

/-- Extract the final state of a non-faulting `Jaune.Frame.Exit`. -/
def exitState : Jaune.Frame.Exit → Jaune.Frame.State
  | .finished _ s => s
  | .reverted _ s => s
  | .halted _ s   => s

/-- Generic world-projection preservation: `EvmProjPure proj` covers `EvmWorldPure` (`id`),
    `EvmStoragePure` (`World.state`), and `EvmTStoragePure` (`World.transientStorage`) at once! -/
def EvmProjPure {α : Type} (proj : Jaune.World → α) (fns : Array EvmFn) (ctx : Jaune.CallContext)
    (rank hidden : Nat) (stmt : EvmStmt) : Prop :=
  ∀ s : Jaune.Frame.State,
    match evalStmt fns ctx rank stmt hidden s with
    | .cont s' => proj s'.world = proj s.world
    | .halt (.ok e) => proj (exitState e).world = proj s.world
    | .halt (.error _) => True

/-- Exact world-state purity: every continuation state AND every non-faulting halt/revert/finish
    exit preserves `s.world` identically (persistent storage, balances, code, AND EIP-1153
    transient storage are all untouched). -/
abbrev EvmWorldPure := EvmProjPure (id : Jaune.World → Jaune.World)

/-- Persistent-storage purity: preserves `s.world.state` identically (allowing EIP-1153 `TSTORE`!). -/
abbrev EvmStoragePure := EvmProjPure Jaune.World.state

/-- Transient-storage purity: preserves `s.world.transientStorage` identically (allowing `SSTORE`!). -/
abbrev EvmTStoragePure := EvmProjPure Jaune.World.transientStorage

theorem EvmWorldPure.toStoragePure {fns ctx rank hidden stmt}
    (h : EvmWorldPure fns ctx rank hidden stmt) :
    EvmStoragePure fns ctx rank hidden stmt := by
  intro s; have hs := h s
  cases hEv : evalStmt fns ctx rank stmt hidden s with
  | cont s' => rw [hEv] at hs; exact congrArg Jaune.World.state hs
  | halt res =>
    rw [hEv] at hs
    cases res with
    | error _ => trivial
    | ok e => exact congrArg Jaune.World.state hs

theorem EvmWorldPure.toTStoragePure {fns ctx rank hidden stmt}
    (h : EvmWorldPure fns ctx rank hidden stmt) :
    EvmTStoragePure fns ctx rank hidden stmt := by
  intro s; have hs := h s
  cases hEv : evalStmt fns ctx rank stmt hidden s with
  | cont s' => rw [hEv] at hs; exact congrArg Jaune.World.transientStorage hs
  | halt res =>
    rw [hEv] at hs
    cases res with
    | error _ => trivial
    | ok e => exact congrArg Jaune.World.transientStorage hs

/-! ### Glue-Step & Family-Level World Preservation Lemmas Directly Against `Jaune` -/

private theorem chargeGas_world (s : Jaune.Frame.State) (cost : Nat) :
    match s.chargeGas cost with
    | .error (_, t) => t.world = s.world
    | .ok t => t.world = s.world := by
  unfold Jaune.Frame.State.chargeGas Jaune.Frame.State.liftMachine Jaune.Machine.chargeGas
  cases Jaune.safeSub s.machine.gasLeft cost <;> rfl

private theorem push_world (s : Jaune.Frame.State) (w : Jaune.U256) :
    match s.push w with
    | .error (_, t) => t.world = s.world
    | .ok t => t.world = s.world := by
  unfold Jaune.Frame.State.push Jaune.Frame.State.liftMachine Jaune.Machine.push
  by_cases hRoom : s.machine.stack.length < 1024 <;> simp [hRoom]

private theorem pop_world (s : Jaune.Frame.State) :
    match s.pop with
    | .error (_, t) => t.world = s.world
    | .ok (_, t) => t.world = s.world := by
  unfold Jaune.Frame.State.pop Jaune.Frame.State.liftMachineValue Jaune.Machine.pop
  cases s.machine.stack <;> rfl

private theorem stepGlueJumpdest_world (s : Jaune.Frame.State) :
    match stepGlueJumpdest s with
    | .error e => (exitState e).world = s.world
    | .ok t => t.world = s.world := by
  unfold stepGlueJumpdest
  have h := chargeGas_world s Jaune.Gas.jumpdest
  cases hc : s.chargeGas Jaune.Gas.jumpdest <;> rw [hc] at h <;> exact h

private theorem stepGluePush2_world (s : Jaune.Frame.State) (w : Jaune.U256) :
    match stepGluePush2 s w with
    | .error e => (exitState e).world = s.world
    | .ok t => t.world = s.world := by
  unfold stepGluePush2
  have h1 := chargeGas_world s Jaune.Gas.veryLow
  cases hc : s.chargeGas Jaune.Gas.veryLow with
  | error e => rcases e with ⟨_, _⟩; rw [hc] at h1; exact h1
  | ok s1 =>
    rw [hc] at h1; dsimp only at h1 ⊢
    have h2 := push_world s1 w
    cases hp : s1.push w <;> rw [hp] at h2
    · dsimp only at h2 ⊢; exact h2.trans h1
    · dsimp only at h2 ⊢; exact h2.trans h1

private theorem stepGlueJump_world (s : Jaune.Frame.State) :
    match stepGlueJump s with
    | .error e => (exitState e).world = s.world
    | .ok t => t.world = s.world := by
  unfold stepGlueJump
  have h1 := pop_world s
  cases hp : s.pop with
  | error e => rcases e with ⟨_, _⟩; rw [hp] at h1; exact h1
  | ok p1 =>
    rcases p1 with ⟨_, s1⟩; rw [hp] at h1; dsimp only at h1 ⊢
    have h2 := chargeGas_world s1 Jaune.Gas.mid
    cases hc : s1.chargeGas Jaune.Gas.mid <;> rw [hc] at h2
    · dsimp only at h2 ⊢; exact h2.trans h1
    · dsimp only at h2 ⊢; exact h2.trans h1

private theorem stepGlueJumpi_world (s : Jaune.Frame.State) :
    match stepGlueJumpi s with
    | .error e => (exitState e).world = s.world
    | .ok (_, t) => t.world = s.world := by
  unfold stepGlueJumpi
  have h1 := pop_world s
  cases hp1 : s.pop with
  | error e => rcases e with ⟨_, _⟩; rw [hp1] at h1; exact h1
  | ok p1 =>
    rcases p1 with ⟨_, s1⟩; rw [hp1] at h1; dsimp only at h1 ⊢
    have h2 := pop_world s1
    cases hp2 : s1.pop with
    | error e => rcases e with ⟨_, _⟩; rw [hp2] at h2; dsimp only at h2 ⊢; exact h2.trans h1
    | ok p2 =>
      rcases p2 with ⟨_, s2⟩; rw [hp2] at h2; dsimp only at h2 ⊢
      have h3 := chargeGas_world s2 Jaune.Gas.high
      cases hc : s2.chargeGas Jaune.Gas.high <;> rw [hc] at h3
      · dsimp only at h3 ⊢; exact h3.trans (h2.trans h1)
      · dsimp only at h3 ⊢; exact h3.trans (h2.trans h1)

private theorem liftMachine_world (s : Jaune.Frame.State)
    (f : Jaune.Machine → Except (Jaune.ExceptionalHalt × Jaune.Machine) Jaune.Machine) :
    match s.liftMachine f with
    | .error (_, t) => t.world = s.world
    | .ok t => t.world = s.world := by
  unfold Jaune.Frame.State.liftMachine
  cases f s.machine <;> rfl

private theorem liftLog_world (s : Jaune.Frame.State)
    (r : Except (Jaune.ExceptionalHalt × Jaune.Machine) (Jaune.Machine × Jaune.Log)) :
    match s.liftLog r with
    | .error (_, t) => t.world = s.world
    | .ok t => t.world = s.world := by
  unfold Jaune.Frame.State.liftLog
  cases r <;> rfl

private theorem applyReadTouch_world (rules : Jaune.ForkRules) (t : Jaune.ReadTouch) (s : Jaune.Frame.State) :
    (s.applyReadTouch rules t).world = s.world := by
  rcases t with ⟨w, r⟩
  unfold Jaune.Frame.State.applyReadTouch
  cases w with
  | none =>
    cases r with
    | none => rfl
    | some kr => cases kr <;> rfl
  | some kw =>
    cases kw <;> cases r with
    | none => rfl
    | some kr => cases kr <;> rfl

private theorem liftRead_world (rules : Jaune.ForkRules) (s : Jaune.Frame.State)
    (core : Jaune.Machine → Except (Jaune.ExceptionalHalt × Jaune.Machine × Jaune.ReadTouch)
      (Jaune.Machine × Jaune.ReadTouch)) :
    match s.liftRead rules core with
    | .error (_, t) => t.world = s.world
    | .ok t => t.world = s.world := by
  unfold Jaune.Frame.State.liftRead
  cases core s.machine with
  | error e => rcases e with ⟨_, _, t⟩; exact applyReadTouch_world rules t _
  | ok p => rcases p with ⟨_, t⟩; exact applyReadTouch_world rules t _

private theorem stepGlueIszero_world (ctx : Jaune.CallContext) (s : Jaune.Frame.State) :
    match stepGlueIszero ctx s with
    | .error e => (exitState e).world = s.world
    | .ok t => t.world = s.world := by
  unfold stepGlueIszero Jaune.PlainOp.stepCore Jaune.PlainOp.family Jaune.Family.step
  dsimp only
  have h := liftMachine_world s ((Jaune.WordRow.unary (Jaune.U256.eqCheck · 0) Jaune.Gas.veryLow).step ctx.block.rules.opcodes ⟨0, ctx⟩)
  generalize hr : s.liftMachine ((Jaune.WordRow.unary (Jaune.U256.eqCheck · 0) Jaune.Gas.veryLow).step ctx.block.rules.opcodes ⟨0, ctx⟩) = res at h ⊢
  cases res with
  | error e => rcases e with ⟨_, _⟩; dsimp only [exitState] at h ⊢; exact h
  | ok _ => dsimp only at h ⊢; exact h

private theorem applyStoreTouch_state_of_transient (rules : Jaune.ForkRules) (recip : Jaune.Address)
    (t : Jaune.StoreTouch) (s : Jaune.Frame.State)
    (hNoStor : ∀ k v, t.write ≠ some (.storage k v)) :
    (s.applyStoreTouch rules recip t).world.state = s.world.state := by
  rcases t with ⟨rs, wk, nr, ra, wr⟩
  dsimp only at hNoStor
  unfold Jaune.Frame.State.applyStoreTouch
  cases rs <;> cases wk <;> cases nr <;> cases ra <;> cases wr
  all_goals try rfl
  all_goals rename_i w; cases w with
  | storage k v => exact absurd rfl (hNoStor k v)
  | transient _ _ => rfl

private theorem applyStoreTouch_tstorage_of_persistent (rules : Jaune.ForkRules) (recip : Jaune.Address)
    (t : Jaune.StoreTouch) (s : Jaune.Frame.State)
    (hNoTrans : ∀ k v, t.write ≠ some (.transient k v)) :
    (s.applyStoreTouch rules recip t).world.transientStorage = s.world.transientStorage := by
  rcases t with ⟨rs, wk, nr, ra, wr⟩
  dsimp only at hNoTrans
  unfold Jaune.Frame.State.applyStoreTouch
  cases rs <;> cases wk <;> cases nr <;> cases ra <;> cases wr
  all_goals try rfl
  all_goals rename_i w; cases w with
  | storage _ _ => rfl
  | transient k v => exact absurd rfl (hNoTrans k v)

private theorem sstoreRow_tstorage_pure (rules : Jaune.ForkRules) (ctx : Jaune.CallContext)
    (s : Jaune.Frame.State) :
    match s.liftStore rules ctx.recipient
        ((Jaune.SstoreRow.ofRules rules).step ctx.isStatic (s.slotView ctx.recipient ctx.tx.originalState)) with
    | .error (_, t) => t.world.transientStorage = s.world.transientStorage
    | .ok t => t.world.transientStorage = s.world.transientStorage := by
  generalize hRow : Jaune.SstoreRow.ofRules rules = row
  unfold Jaune.Frame.State.liftStore Jaune.SstoreRow.step
  by_cases hSF : (row.staticFirst && ctx.isStatic) = true
  · simp only [hSF, ↓reduceIte]
    exact applyStoreTouch_tstorage_of_persistent rules ctx.recipient {} _ (fun _ _ h => by cases h)
  · simp only [hSF, Bool.false_eq_true, ↓reduceIte]
    cases s.machine.pop with
    | error e =>
      rcases e with ⟨_, _⟩; dsimp only
      exact applyStoreTouch_tstorage_of_persistent rules ctx.recipient {} _ (fun _ _ h => by cases h)
    | ok p1 =>
      rcases p1 with ⟨k, m1⟩; dsimp only
      cases m1.pop with
      | error e =>
        rcases e with ⟨_, _⟩; dsimp only
        exact applyStoreTouch_tstorage_of_persistent rules ctx.recipient {} _ (fun _ _ h => by cases h)
      | ok p2 =>
        rcases p2 with ⟨v, m2⟩; dsimp only
        by_cases hSent : m2.gasLeft < row.sentry (row.tracksWarmth && (s.slotView ctx.recipient ctx.tx.originalState k).cold)
        · simp only [hSent, ↓reduceIte]
          exact applyStoreTouch_tstorage_of_persistent rules ctx.recipient {} _ (fun _ _ h => by cases h)
        · simp only [hSent, ↓reduceIte]
          cases (m2.creditStateGasRefund _).chargeGas _ with
          | error e =>
            rcases e with ⟨_, _⟩; dsimp only
            exact applyStoreTouch_tstorage_of_persistent rules ctx.recipient _ _ (fun _ _ h => by cases h)
          | ok m4 =>
            dsimp only
            cases m4.chargeStateGas _ with
            | error e =>
              rcases e with ⟨_, _⟩; dsimp only
              exact applyStoreTouch_tstorage_of_persistent rules ctx.recipient _ _ (fun _ _ h => by cases h)
            | ok m5 =>
              dsimp only
              by_cases hSt2 : (!row.staticFirst && ctx.isStatic) = true
              · simp only [hSt2, ↓reduceIte]
                exact applyStoreTouch_tstorage_of_persistent rules ctx.recipient _ _ (fun _ _ h => by cases h)
              · simp only [hSt2, Bool.false_eq_true, ↓reduceIte]
                exact applyStoreTouch_tstorage_of_persistent rules ctx.recipient _ _ (fun _ _ h => by injection h with h'; cases h')

private theorem tstoreRow_state_pure (rules : Jaune.ForkRules) (ctx : Jaune.CallContext)
    (s : Jaune.Frame.State) :
    match s.liftStore rules ctx.recipient
        ((Jaune.TstoreRow.ofRules rules).step rules.opcodes ctx.isStatic) with
    | .error (_, t) => t.world.state = s.world.state
    | .ok t => t.world.state = s.world.state := by
  generalize hRow : Jaune.TstoreRow.ofRules rules = row
  unfold Jaune.Frame.State.liftStore Jaune.TstoreRow.step
  by_cases hAv : (!row.available rules.opcodes) = true
  · simp only [hAv, ↓reduceIte]
    exact applyStoreTouch_state_of_transient rules ctx.recipient {} _ (fun _ _ h => by cases h)
  · simp only [hAv, Bool.false_eq_true, ↓reduceIte]
    by_cases hSF : (row.staticFirst && ctx.isStatic) = true
    · simp only [hSF, ↓reduceIte]
      exact applyStoreTouch_state_of_transient rules ctx.recipient {} _ (fun _ _ h => by cases h)
    · simp only [hSF, Bool.false_eq_true, ↓reduceIte]
      cases s.machine.pop with
      | error e =>
        rcases e with ⟨_, _⟩; dsimp only
        exact applyStoreTouch_state_of_transient rules ctx.recipient {} _ (fun _ _ h => by cases h)
      | ok p1 =>
        rcases p1 with ⟨k, m1⟩; dsimp only
        cases m1.pop with
        | error e =>
          rcases e with ⟨_, _⟩; dsimp only
          exact applyStoreTouch_state_of_transient rules ctx.recipient {} _ (fun _ _ h => by cases h)
        | ok p2 =>
          rcases p2 with ⟨v, m2⟩; dsimp only
          cases m2.chargeGas row.gasCost with
          | error e =>
            rcases e with ⟨_, _⟩; dsimp only
            exact applyStoreTouch_state_of_transient rules ctx.recipient {} _ (fun _ _ h => by cases h)
          | ok m3 =>
            dsimp only
            by_cases hSt2 : (!row.staticFirst && ctx.isStatic) = true
            · simp only [hSt2, ↓reduceIte]
              exact applyStoreTouch_state_of_transient rules ctx.recipient {} _ (fun _ _ h => by cases h)
            · simp only [hSt2, Bool.false_eq_true, ↓reduceIte]
              exact applyStoreTouch_state_of_transient rules ctx.recipient _ _ (fun _ _ h => by injection h with h'; cases h')

/-! ### Decidable Core-Opcode Purity Classifiers & Reflected Soundness -/

/-- `true` iff core opcode `op` is allowed and cannot modify persistent or transient world state
    (excludes `SSTORE` `0x55`, `TSTORE` `0x5d`, `CALL` `0xf1`, `CREATE2` `0xf5`, `STATICCALL` `0xfa`). -/
def isWorldPureCoreOp (op : UInt8) : Bool :=
  isAllowedCoreOp op && op != 0x55 && op != 0x5d && op != 0xf1 && op != 0xf5 && op != 0xfa

/-- `true` iff core opcode `op` cannot modify persistent `world.state` (permits EIP-1153 `TSTORE`!). -/
def isStoragePureCoreOp (op : UInt8) : Bool :=
  isAllowedCoreOp op && op != 0x55 && op != 0xf1 && op != 0xf5 && op != 0xfa

/-- `true` iff core opcode `op` cannot modify EIP-1153 `world.transientStorage` (permits `SSTORE`!). -/
def isTStoragePureCoreOp (op : UInt8) : Bool :=
  isAllowedCoreOp op && op != 0x5d && op != 0xf1 && op != 0xf5 && op != 0xfa

private def isNonStoreFamily : Jaune.Family → Bool
  | .store _ => false
  | _ => true

private theorem worldPureCoreOp_is_nonStore_plain :
    ∀ op : UInt8,
      (if !isWorldPureCoreOp op then true
       else if op == 0x5f then true
       else match Jaune.UInt8.toOpClass op with
         | .plain =>
           match Jaune.UInt8.toPlainOp op with
           | some po => isNonStoreFamily (Jaune.PlainOp.family po)
           | none => false
         | _ => false) = true := by
  decide

private theorem storagePureCoreOp_class :
    ∀ op : UInt8,
      isStoragePureCoreOp op = true →
      isWorldPureCoreOp op = true ∨ op = 0x5d := by
  decide

private theorem tstoragePureCoreOp_class :
    ∀ op : UInt8,
      isTStoragePureCoreOp op = true →
      isWorldPureCoreOp op = true ∨ op = 0x55 := by
  decide

theorem prim_worldPure {fns ctx rank hidden p}
    (hPure : (match p with | .pushBytes _ => true | .coreOp op => isWorldPureCoreOp op) = true) :
    EvmWorldPure fns ctx rank hidden (.prim p) := by
  intro s
  unfold evalStmt evalPrimOp
  cases p with
  | pushBytes bs =>
    cases hp : primOpToNextOp (.pushBytes bs) with
    | none => rfl
    | some n =>
      dsimp only [primOpToNextOp] at hp
      split at hp
      · injection hp with hp; subst hp
        unfold runNextOpJaune Jaune.NextOp.step Jaune.Family.step Jaune.Step.ofHalt
        dsimp only
        have h := liftMachine_world (padHiddenStack hidden s)
          ((Jaune.NextOp.pushRow bs).step ctx.block.rules.opcodes ⟨0, ctx⟩)
        generalize (padHiddenStack hidden s).liftMachine
          ((Jaune.NextOp.pushRow bs).step ctx.block.rules.opcodes ⟨0, ctx⟩) = res at h ⊢
        cases res with
        | error e => rcases e with ⟨_, _⟩; simpa [exitState, padHiddenStack, stripHiddenStack, setStateStack] using h
        | ok _ => simpa [padHiddenStack, stripHiddenStack, setStateStack] using h
      · cases hp
  | coreOp op =>
    have hCls := worldPureCoreOp_is_nonStore_plain op
    simp only [hPure, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hCls
    by_cases h5f : op == 0x5f
    · have hop := beq_iff_eq.mp h5f; subst hop
      simp only [primOpToNextOp, beq_self_eq_true, ↓reduceIte]
      unfold runNextOpJaune Jaune.NextOp.step Jaune.Family.step Jaune.Step.ofHalt
      dsimp only
      have h := liftMachine_world (padHiddenStack hidden s)
        ((Jaune.NextOp.pushRow []).step ctx.block.rules.opcodes ⟨0, ctx⟩)
      generalize (padHiddenStack hidden s).liftMachine
        ((Jaune.NextOp.pushRow []).step ctx.block.rules.opcodes ⟨0, ctx⟩) = res at h ⊢
      cases res with
      | error e => rcases e with ⟨_, _⟩; simpa [exitState, padHiddenStack, stripHiddenStack, setStateStack] using h
      | ok _ => simpa [padHiddenStack, stripHiddenStack, setStateStack] using h
    · simp only [h5f, Bool.false_eq_true, ↓reduceIte] at hCls
      have hAllow : isAllowedCoreOp op = true := by
        unfold isWorldPureCoreOp at hPure
        simp only [Bool.and_eq_true] at hPure
        exact hPure.1.1.1.1.1
      cases hOpCls : Jaune.UInt8.toOpClass op with
      | plain =>
        rw [hOpCls] at hCls
        cases hPo : Jaune.UInt8.toPlainOp op with
        | none => rw [hPo] at hCls; cases hCls
        | some po =>
          rw [hPo] at hCls
          have hDec : primOpToNextOp (.coreOp op) = some (.plain po) := by
            simp [primOpToNextOp, h5f, hAllow, hOpCls, hPo]
          rw [hDec]
          unfold runNextOpJaune Jaune.NextOp.step Jaune.PlainOp.step Jaune.PlainOp.stepCore Jaune.Family.step Jaune.Step.ofHalt
          dsimp only
          cases hF : Jaune.PlainOp.family po with
          | word row =>
            dsimp only
            have h := liftMachine_world (padHiddenStack hidden s) (row.step ctx.block.rules.opcodes ⟨0, ctx⟩)
            generalize (padHiddenStack hidden s).liftMachine (row.step ctx.block.rules.opcodes ⟨0, ctx⟩) = res at h ⊢
            cases res with | error e => rcases e with ⟨_, _⟩; simpa [exitState, padHiddenStack, stripHiddenStack, setStateStack] using h | ok _ => simpa [padHiddenStack, stripHiddenStack, setStateStack] using h
          | shuffle row =>
            dsimp only
            have h := liftMachine_world (padHiddenStack hidden s) (row.step ctx.block.rules.opcodes)
            generalize (padHiddenStack hidden s).liftMachine (row.step ctx.block.rules.opcodes) = res at h ⊢
            cases res with | error e => rcases e with ⟨_, _⟩; simpa [exitState, padHiddenStack, stripHiddenStack, setStateStack] using h | ok _ => simpa [padHiddenStack, stripHiddenStack, setStateStack] using h
          | memory row =>
            dsimp only
            have h := liftMachine_world (padHiddenStack hidden s) (row.step ctx.block.rules.opcodes ctx)
            generalize (padHiddenStack hidden s).liftMachine (row.step ctx.block.rules.opcodes ctx) = res at h ⊢
            cases res with | error e => rcases e with ⟨_, _⟩; simpa [exitState, padHiddenStack, stripHiddenStack, setStateStack] using h | ok _ => simpa [padHiddenStack, stripHiddenStack, setStateStack] using h
          | log row =>
            dsimp only
            have h := liftLog_world (padHiddenStack hidden s) (row.step ctx (padHiddenStack hidden s).machine)
            generalize (padHiddenStack hidden s).liftLog (row.step ctx (padHiddenStack hidden s).machine) = res at h ⊢
            cases res with | error e => rcases e with ⟨_, _⟩; simpa [exitState, padHiddenStack, stripHiddenStack, setStateStack] using h | ok _ => simpa [padHiddenStack, stripHiddenStack, setStateStack] using h
          | read row =>
            dsimp only
            have h := liftRead_world ctx.block.rules (padHiddenStack hidden s) (row.step ctx.block.rules ctx (padHiddenStack hidden s).readView)
            generalize (padHiddenStack hidden s).liftRead ctx.block.rules (row.step ctx.block.rules ctx (padHiddenStack hidden s).readView) = res at h ⊢
            cases res with | error e => rcases e with ⟨_, _⟩; simpa [exitState, padHiddenStack, stripHiddenStack, setStateStack] using h | ok _ => simpa [padHiddenStack, stripHiddenStack, setStateStack] using h
          | store _ => dsimp only at hCls; rw [hF] at hCls; cases hCls
      | message => rw [hOpCls] at hCls; cases hCls
      | jump => rw [hOpCls] at hCls; cases hCls
      | halt => rw [hOpCls] at hCls; cases hCls
      | push => rw [hOpCls] at hCls; cases hCls

theorem prim_storagePure {fns ctx rank hidden p}
    (hPure : (match p with | .pushBytes _ => true | .coreOp op => isStoragePureCoreOp op) = true) :
    EvmStoragePure fns ctx rank hidden (.prim p) := by
  cases p with
  | pushBytes bs => exact (prim_worldPure (p := .pushBytes bs) rfl).toStoragePure
  | coreOp op =>
    rcases storagePureCoreOp_class op hPure with hW | rfl
    · exact (prim_worldPure (p := .coreOp op) hW).toStoragePure
    · intro s
      unfold evalStmt evalPrimOp
      have hDec : primOpToNextOp (.coreOp 0x5d) = some (.plain .tstore) := by decide
      rw [hDec]
      unfold runNextOpJaune Jaune.NextOp.step Jaune.PlainOp.step Jaune.PlainOp.stepCore
        Jaune.PlainOp.family Jaune.Family.step Jaune.Step.ofHalt
      dsimp only
      have h := tstoreRow_state_pure ctx.block.rules ctx (padHiddenStack hidden s)
      generalize (padHiddenStack hidden s).liftStore ctx.block.rules ctx.recipient
        ((Jaune.TstoreRow.ofRules ctx.block.rules).step ctx.block.rules.opcodes ctx.isStatic) = res at h ⊢
      cases res with | error e => rcases e with ⟨_, _⟩; simpa [exitState, padHiddenStack, stripHiddenStack, setStateStack] using h | ok _ => simpa [padHiddenStack, stripHiddenStack, setStateStack] using h

theorem prim_tstoragePure {fns ctx rank hidden p}
    (hPure : (match p with | .pushBytes _ => true | .coreOp op => isTStoragePureCoreOp op) = true) :
    EvmTStoragePure fns ctx rank hidden (.prim p) := by
  cases p with
  | pushBytes bs => exact (prim_worldPure (p := .pushBytes bs) rfl).toTStoragePure
  | coreOp op =>
    rcases tstoragePureCoreOp_class op hPure with hW | rfl
    · exact (prim_worldPure (p := .coreOp op) hW).toTStoragePure
    · intro s
      unfold evalStmt evalPrimOp
      have hDec : primOpToNextOp (.coreOp 0x55) = some (.plain .sstore) := by decide
      rw [hDec]
      unfold runNextOpJaune Jaune.NextOp.step Jaune.PlainOp.step Jaune.PlainOp.stepCore
        Jaune.PlainOp.family Jaune.Family.step Jaune.Step.ofHalt
      dsimp only
      have h := sstoreRow_tstorage_pure ctx.block.rules ctx (padHiddenStack hidden s)
      generalize (padHiddenStack hidden s).liftStore ctx.block.rules ctx.recipient
        ((Jaune.SstoreRow.ofRules ctx.block.rules).step ctx.isStatic
          ((padHiddenStack hidden s).slotView ctx.recipient ctx.tx.originalState)) = res at h ⊢
      cases res with | error e => rcases e with ⟨_, _⟩; simpa [exitState, padHiddenStack, stripHiddenStack, setStateStack] using h | ok _ => simpa [padHiddenStack, stripHiddenStack, setStateStack] using h

theorem halt_worldPure {fns ctx rank hidden hop} :
    EvmWorldPure fns ctx rank hidden (.halt hop) := by
  intro s
  unfold evalStmt evalHaltOp
  cases hop with
  | stop => rfl
  | invalid => rfl
  | returnOp =>
    unfold Jaune.HaltOp.step Jaune.Frame.Exit.catchHalt
    simp only [bind, Except.bind, pure, Except.pure, Jaune.Frame.State.popToNat,
      Jaune.Frame.State.liftMachineValue, Jaune.Machine.popToNat, Jaune.Machine.pop]
    cases (padHiddenStack hidden s).machine.stack with
    | nil => rfl
    | cons w1 r1 =>
      cases r1 with
      | nil => rfl
      | cons w2 r2 =>
        simp only [padHiddenStack, setStateStack, Jaune.Frame.State.withMachine]
        let s2 : Jaune.Frame.State :=
          { s with machine := { s.machine with stack := r2 } }
        have hc := chargeGas_world s2 (s2.memoryExpansionCost [(w1.toNat, w2.toNat)])
        cases hcg : Jaune.Frame.State.chargeGas (s2.memoryExpansionCost [(w1.toNat, w2.toNat)]) s2 with
        | error e =>
          rw [hcg] at hc; rcases e with ⟨_, _⟩
          simpa [exitState, s2, hcg] using hc
        | ok _ =>
          rw [hcg] at hc
          simpa [exitState, s2, hcg] using hc
  | revertOp =>
    unfold Jaune.HaltOp.step Jaune.Frame.Exit.catchHalt
    simp only [bind, Except.bind, pure, Except.pure, Jaune.Frame.State.popToNat,
      Jaune.Frame.State.liftMachineValue, Jaune.Machine.popToNat, Jaune.Machine.pop]
    cases (padHiddenStack hidden s).machine.stack with
    | nil => rfl
    | cons w1 r1 =>
      cases r1 with
      | nil => rfl
      | cons w2 r2 =>
        simp only [padHiddenStack, setStateStack, Jaune.Frame.State.withMachine]
        let s2 : Jaune.Frame.State :=
          { s with machine := { s.machine with stack := r2 } }
        have hc := chargeGas_world s2 (s2.memoryExpansionCost [(w1.toNat, w2.toNat)])
        cases hcg : Jaune.Frame.State.chargeGas (s2.memoryExpansionCost [(w1.toNat, w2.toNat)]) s2 with
        | error e =>
          rw [hcg] at hc; rcases e with ⟨_, _⟩
          simpa [exitState, s2, hcg] using hc
        | ok _ =>
          rw [hcg] at hc
          simpa [exitState, s2, hcg] using hc

/-! ### Generic Structural Frame-Preservation Combinators (Parameterized by Any Projection `proj : World → α`) -/

theorem projPure_skip {α : Type} {proj : Jaune.World → α} {fns ctx rank hidden} :
    EvmProjPure proj fns ctx rank hidden .skip := by
  intro s; unfold evalStmt; rfl

theorem projPure_halt {α : Type} {proj : Jaune.World → α} {fns ctx rank hidden hop} :
    EvmProjPure proj fns ctx rank hidden (.halt hop) := by
  intro s
  have h := halt_worldPure (fns := fns) (ctx := ctx) (rank := rank) (hidden := hidden) (hop := hop) s
  cases hEv : evalStmt fns ctx rank (.halt hop) hidden s with
  | cont s' => rw [hEv] at h; exact congrArg proj h
  | halt res =>
    rw [hEv] at h
    cases res with
    | error _ => trivial
    | ok e => exact congrArg proj h

/-- Lift any `EvmWorldPure` proof to an arbitrary world projection `proj : Jaune.World → α`. -/
theorem EvmWorldPure.toProjPure {α : Type} (proj : Jaune.World → α)
    {fns ctx rank hidden stmt} (h : EvmWorldPure fns ctx rank hidden stmt) :
    EvmProjPure proj fns ctx rank hidden stmt := by
  intro s
  have hs := h s
  cases hEv : evalStmt fns ctx rank stmt hidden s with
  | cont s' => rw [hEv] at hs; exact congrArg proj hs
  | halt res =>
    rw [hEv] at hs
    cases res with
    | error _ => trivial
    | ok e => exact congrArg proj hs

/-- `pushWord w` is unconditionally world-pure for ANY `w : Word` without ever evaluating `w`
    (so `keccak256Word` / `abiSelectorLeftWord` constants are never forced in kernel WHNF!). -/
theorem projPure_pushWord {α : Type} {proj : Jaune.World → α} {fns ctx rank hidden} (w : Word) :
    EvmProjPure proj fns ctx rank hidden (pushWord w) := by
  apply EvmWorldPure.toProjPure proj
  unfold pushWord
  split
  · exact prim_worldPure (p := .coreOp 0x5f) (by decide)
  · exact prim_worldPure (p := .pushBytes _) rfl

/-- `pushNat n` is unconditionally world-pure for any `n : Nat`. -/
theorem projPure_pushNat {α : Type} {proj : Jaune.World → α} {fns ctx rank hidden} (n : Nat) :
    EvmProjPure proj fns ctx rank hidden (pushNat n) :=
  projPure_pushWord _

/-- `pushU32 v` is unconditionally world-pure for any `v : UInt32`. -/
theorem projPure_pushU32 {α : Type} {proj : Jaune.World → α} {fns ctx rank hidden} (v : UInt32) :
    EvmProjPure proj fns ctx rank hidden (pushU32 v) :=
  projPure_pushWord _

/-- Any world-pure primitive opcode is pure under every world projection `proj`. -/
theorem projPure_prim_world {α : Type} {proj : Jaune.World → α} {fns ctx rank hidden p}
    (hPure : (match p with | .pushBytes _ => true | .coreOp op => isWorldPureCoreOp op) = true) :
    EvmProjPure proj fns ctx rank hidden (.prim p) :=
  (prim_worldPure hPure).toProjPure proj

theorem projPure_seq {α : Type} {proj : Jaune.World → α} {fns ctx rank hidden s1 s2}
    (h1 : EvmProjPure proj fns ctx rank hidden s1)
    (h2 : EvmProjPure proj fns ctx rank hidden s2) :
    EvmProjPure proj fns ctx rank hidden (.seq s1 s2) := by
  intro s
  unfold evalStmt
  have hp1 := h1 s
  cases hEv1 : evalStmt fns ctx rank s1 hidden s with
  | halt res => rw [hEv1] at hp1; exact hp1
  | cont sMid =>
    rw [hEv1] at hp1
    dsimp only at hp1 ⊢
    have hp2 := h2 sMid
    cases hEv2 : evalStmt fns ctx rank s2 hidden sMid with
    | cont sEnd => rw [hEv2] at hp2; exact hp2.trans hp1
    | halt res =>
      rw [hEv2] at hp2
      cases res with
      | error _ => trivial
      | ok e => exact hp2.trans hp1

theorem projPure_ifNz {α : Type} {proj : Jaune.World → α} {fns ctx rank hidden t e}
    (ht : EvmProjPure proj fns ctx rank hidden t)
    (he : EvmProjPure proj fns ctx rank hidden e) :
    EvmProjPure proj fns ctx rank hidden (.ifNz t e) := by
  intro s
  unfold evalStmt
  have hIz := stepGlueIszero_world ctx (padHiddenStack hidden s)
  cases h1 : stepGlueIszero ctx (padHiddenStack hidden s) with
  | error ex => rw [h1] at hIz; exact congrArg proj hIz
  | ok sIz =>
    rw [h1] at hIz; dsimp only
    have hP2 := stepGluePush2_world sIz 0
    cases h2 : stepGluePush2 sIz 0 with
    | error ex => rw [h2] at hP2; exact congrArg proj (hP2.trans hIz)
    | ok sP2 =>
      rw [h2] at hP2; dsimp only
      have hJi := stepGlueJumpi_world sP2
      cases h3 : stepGlueJumpi sP2 with
      | error ex => rw [h3] at hJi; exact congrArg proj (hJi.trans (hP2.trans hIz))
      | ok pair =>
        rcases pair with ⟨izCond, sJi⟩
        rw [h3] at hJi; dsimp only
        have hPre : sJi.world = s.world := hJi.trans (hP2.trans hIz)
        by_cases hz : izCond = 0
        · simp only [hz, ↓reduceIte]
          have hT := ht (stripHiddenStack hidden sJi)
          cases hEvT : evalStmt fns ctx rank t hidden (stripHiddenStack hidden sJi) with
          | halt res =>
            rw [hEvT] at hT
            cases res with
            | error _ => trivial
            | ok ex => exact hT.trans (congrArg proj hPre)
          | cont sThen =>
            rw [hEvT] at hT; dsimp only
            have hJp2 := stepGluePush2_world (padHiddenStack hidden sThen) 0
            cases h4 : stepGluePush2 (padHiddenStack hidden sThen) 0 with
            | error ex => rw [h4] at hJp2; exact (congrArg proj hJp2).trans (hT.trans (congrArg proj hPre))
            | ok sJp2 =>
              rw [h4] at hJp2; dsimp only
              have hJ := stepGlueJump_world sJp2
              cases h5 : stepGlueJump sJp2 with
              | error ex => rw [h5] at hJ; exact (congrArg proj (hJ.trans hJp2)).trans (hT.trans (congrArg proj hPre))
              | ok sJmp =>
                rw [h5] at hJ; dsimp only
                have hJd := stepGlueJumpdest_world sJmp
                cases h6 : stepGlueJumpdest sJmp with
                | error ex => rw [h6] at hJd; exact (congrArg proj (hJd.trans (hJ.trans hJp2))).trans (hT.trans (congrArg proj hPre))
                | ok sJoin => rw [h6] at hJd; exact (congrArg proj (hJd.trans (hJ.trans hJp2))).trans (hT.trans (congrArg proj hPre))
        · simp only [hz, ↓reduceIte]
          have hE0 := stepGlueJumpdest_world sJi
          cases h4 : stepGlueJumpdest sJi with
          | error ex => rw [h4] at hE0; exact congrArg proj (hE0.trans hPre)
          | ok sE0 =>
            rw [h4] at hE0; dsimp only
            have hE := he (stripHiddenStack hidden sE0)
            cases hEvE : evalStmt fns ctx rank e hidden (stripHiddenStack hidden sE0) with
            | halt res =>
              rw [hEvE] at hE
              cases res with
              | error _ => trivial
              | ok ex => exact hE.trans (congrArg proj (hE0.trans hPre))
            | cont sE1 =>
              rw [hEvE] at hE; dsimp only
              have hJd := stepGlueJumpdest_world (padHiddenStack hidden sE1)
              cases h5 : stepGlueJumpdest (padHiddenStack hidden sE1) with
              | error ex => rw [h5] at hJd; exact (congrArg proj hJd).trans (hE.trans (congrArg proj (hE0.trans hPre)))
              | ok sJoin => rw [h5] at hJd; exact (congrArg proj hJd).trans (hE.trans (congrArg proj (hE0.trans hPre)))

private theorem projPure_whileLoop {α : Type} {proj : Jaune.World → α} (ctx : Jaune.CallContext)
    (evalCond evalBody : Jaune.Frame.State → StmtResult) (hidden : Nat)
    (hCond : ∀ s, match evalCond s with | .cont s' => proj s'.world = proj s.world | .halt (.ok e) => proj (exitState e).world = proj s.world | .halt (.error _) => True)
    (hBody : ∀ s, match evalBody s with | .cont s' => proj s'.world = proj s.world | .halt (.ok e) => proj (exitState e).world = proj s.world | .halt (.error _) => True) :
    ∀ (fuel : Nat) (s : Jaune.Frame.State),
      match evalWhileLoop ctx evalCond evalBody hidden fuel s with
      | .cont s' => proj s'.world = proj s.world
      | .halt (.ok e) => proj (exitState e).world = proj s.world
      | .halt (.error _) => True
  | 0, _ => trivial
  | fuel + 1, s => by
    unfold evalWhileLoop
    have h1w := stepGlueJumpdest_world (padHiddenStack hidden s)
    cases h1 : stepGlueJumpdest (padHiddenStack hidden s) with
    | error ex => rw [h1] at h1w; exact congrArg proj h1w
    | ok sJd =>
      rw [h1] at h1w; dsimp only
      have h2w := hCond (stripHiddenStack hidden sJd)
      cases h2 : evalCond (stripHiddenStack hidden sJd) with
      | halt res =>
        rw [h2] at h2w
        cases res with
        | error _ => trivial
        | ok ex => exact h2w.trans (congrArg proj h1w)
      | cont sCond =>
        rw [h2] at h2w; dsimp only
        have hPreC : proj sCond.world = proj s.world := h2w.trans (congrArg proj h1w)
        have h3w := stepGlueIszero_world ctx (padHiddenStack hidden sCond)
        cases h3 : stepGlueIszero ctx (padHiddenStack hidden sCond) with
        | error ex => rw [h3] at h3w; exact (congrArg proj h3w).trans hPreC
        | ok sIz =>
          rw [h3] at h3w; dsimp only
          have h4w := stepGluePush2_world sIz 0
          cases h4 : stepGluePush2 sIz 0 with
          | error ex => rw [h4] at h4w; exact (congrArg proj (h4w.trans h3w)).trans hPreC
          | ok sP2 =>
            rw [h4] at h4w; dsimp only
            have h5w := stepGlueJumpi_world sP2
            cases h5 : stepGlueJumpi sP2 with
            | error ex => rw [h5] at h5w; exact (congrArg proj (h5w.trans (h4w.trans h3w))).trans hPreC
            | ok pair =>
              rcases pair with ⟨izCond, sJi⟩
              rw [h5] at h5w; dsimp only
              have hPreJi : proj sJi.world = proj s.world :=
                (congrArg proj (h5w.trans (h4w.trans h3w))).trans hPreC
              by_cases hz : izCond = 0
              · simp only [hz, ↓reduceIte]
                have h6w := hBody (stripHiddenStack hidden sJi)
                cases h6 : evalBody (stripHiddenStack hidden sJi) with
                | halt res =>
                  rw [h6] at h6w
                  cases res with
                  | error _ => trivial
                  | ok ex => exact h6w.trans hPreJi
                | cont sAfter =>
                  rw [h6] at h6w; dsimp only
                  have hPreA : proj sAfter.world = proj s.world := h6w.trans hPreJi
                  have h7w := stepGluePush2_world (padHiddenStack hidden sAfter) 0
                  cases h7 : stepGluePush2 (padHiddenStack hidden sAfter) 0 with
                  | error ex => rw [h7] at h7w; exact (congrArg proj h7w).trans hPreA
                  | ok sBp2 =>
                    rw [h7] at h7w; dsimp only
                    have h8w := stepGlueJump_world sBp2
                    cases h8 : stepGlueJump sBp2 with
                    | error ex => rw [h8] at h8w; exact (congrArg proj (h8w.trans h7w)).trans hPreA
                    | ok sBack =>
                      rw [h8] at h8w; dsimp only
                      have hRec := projPure_whileLoop ctx evalCond evalBody hidden hCond hBody fuel (stripHiddenStack hidden sBack)
                      cases hEvR : evalWhileLoop ctx evalCond evalBody hidden fuel (stripHiddenStack hidden sBack) with
                      | cont sEnd =>
                        rw [hEvR] at hRec
                        exact hRec.trans ((congrArg proj (h8w.trans h7w)).trans hPreA)
                      | halt res =>
                        rw [hEvR] at hRec
                        cases res with
                        | error _ => trivial
                        | ok ex => exact hRec.trans ((congrArg proj (h8w.trans h7w)).trans hPreA)
              · simp only [hz, ↓reduceIte]
                have h6w := stepGlueJumpdest_world sJi
                cases h6 : stepGlueJumpdest sJi with
                | error ex => rw [h6] at h6w; exact (congrArg proj h6w).trans hPreJi
                | ok sEx => rw [h6] at h6w; exact (congrArg proj h6w).trans hPreJi

theorem projPure_whileNz {α : Type} {proj : Jaune.World → α} {fns ctx rank hidden c b}
    (hc : EvmProjPure proj fns ctx rank hidden c)
    (hb : EvmProjPure proj fns ctx rank hidden b) :
    EvmProjPure proj fns ctx rank hidden (.whileNz c b) := by
  intro s
  unfold evalStmt
  exact projPure_whileLoop ctx (evalStmt fns ctx rank c hidden) (evalStmt fns ctx rank b hidden)
    hidden hc hb (s.machine.gasMeasure + 1) s

theorem projPure_callFn {α : Type} {proj : Jaune.World → α} {fns ctx rank hidden idx}
    (hBody : ∀ fn, idx < rank → fns[idx]? = some fn →
      ∀ h', EvmProjPure proj fns ctx idx h' fn.body) :
    EvmProjPure proj fns ctx rank hidden (.callFn idx) := by
  intro s
  unfold evalStmt
  cases rank with
  | zero => trivial
  | succ r =>
    by_cases hlt : idx < r + 1
    · simp only [hlt, ↓reduceIte]
      cases hfn : fns[idx]? with
      | none => trivial
      | some fn =>
        dsimp only
        have h1w := stepGluePush2_world (padHiddenStack hidden s) 0
        cases h1 : stepGluePush2 (padHiddenStack hidden s) 0 with
        | error ex => rw [h1] at h1w; exact congrArg proj h1w
        | ok s1 =>
          rw [h1] at h1w; dsimp only
          have h2w := stepGluePush2_world s1 0
          cases h2 : stepGluePush2 s1 0 with
          | error ex => rw [h2] at h2w; exact congrArg proj (h2w.trans h1w)
          | ok s2 =>
            rw [h2] at h2w; dsimp only
            have h3w := stepGlueJump_world s2
            cases h3 : stepGlueJump s2 with
            | error ex => rw [h3] at h3w; exact congrArg proj (h3w.trans (h2w.trans h1w))
            | ok s3 =>
              rw [h3] at h3w; dsimp only
              have h4w := stepGlueJumpdest_world s3
              cases h4 : stepGlueJumpdest s3 with
              | error ex => rw [h4] at h4w; exact congrArg proj (h4w.trans (h3w.trans (h2w.trans h1w)))
              | ok s4 =>
                rw [h4] at h4w; dsimp only
                have hPre4 : s4.world = s.world := h4w.trans (h3w.trans (h2w.trans h1w))
                have hBw := hBody fn hlt hfn (hidden + 1 + s.machine.stack.length) (setStateStack s4 [])
                cases hb : evalStmt fns ctx idx fn.body (hidden + 1 + s.machine.stack.length) (setStateStack s4 []) with
                | halt res =>
                  rw [hb] at hBw
                  cases res with
                  | error _ => trivial
                  | ok ex => exact hBw.trans (congrArg proj hPre4)
                | cont sRet =>
                  rw [hb] at hBw; dsimp only
                  have h5w := stepGlueJump_world (padHiddenStack (hidden + 1 + s.machine.stack.length) sRet)
                  cases h5 : stepGlueJump (padHiddenStack (hidden + 1 + s.machine.stack.length) sRet) with
                  | error ex => rw [h5] at h5w; exact (congrArg proj h5w).trans (hBw.trans (congrArg proj hPre4))
                  | ok s5 =>
                    rw [h5] at h5w; dsimp only
                    have h6w := stepGlueJumpdest_world s5
                    cases h6 : stepGlueJumpdest s5 with
                    | error ex => rw [h6] at h6w; exact (congrArg proj (h6w.trans h5w)).trans (hBw.trans (congrArg proj hPre4))
                    | ok s6 => rw [h6] at h6w; exact (congrArg proj (h6w.trans h5w)).trans (hBw.trans (congrArg proj hPre4))
    · simp only [hlt, ↓reduceIte]

/-! ### Verified Reflection Checkers (`stmtWorldPure`, `stmtStoragePure`, `stmtTStoragePure`) -/

/-- Computable purity checker parameterized by an opcode predicate `opOk`. -/
def stmtPureBy (opOk : UInt8 → Bool) (fns : Array EvmFn) : Nat → EvmStmt → Bool
  | _, .skip => true
  | _, .halt _ => true
  | _, .prim (.pushBytes _) => true
  | _, .prim (.coreOp op) => opOk op
  | r, .seq s1 s2 => stmtPureBy opOk fns r s1 && stmtPureBy opOk fns r s2
  | r, .ifNz t e => stmtPureBy opOk fns r t && stmtPureBy opOk fns r e
  | r, .whileNz c b => stmtPureBy opOk fns r c && stmtPureBy opOk fns r b
  | 0, .callFn _ => true
  | r + 1, .callFn idx =>
    if idx < r + 1 then
      match fns[idx]? with
      | none => true
      | some fn => stmtPureBy opOk fns idx fn.body
    else true

theorem stmtPureBy_sound {α : Type} {proj : Jaune.World → α} (opOk : UInt8 → Bool)
    (hPrim : ∀ fns ctx rank hidden p,
      (match p with | .pushBytes _ => true | .coreOp op => opOk op) = true →
      EvmProjPure proj fns ctx rank hidden (.prim p))
    (fns : Array EvmFn) (ctx : Jaune.CallContext) :
    ∀ (rank : Nat) (stmt : EvmStmt) (hidden : Nat),
      stmtPureBy opOk fns rank stmt = true →
      EvmProjPure proj fns ctx rank hidden stmt := by
  intro rank
  induction rank using Nat.strongRecOn with
  | ind rank ihRank =>
    intro stmt
    induction stmt with
    | skip => intro _ _; exact projPure_skip
    | halt _ => intro _ _; exact projPure_halt
    | prim p =>
      intro hidden h
      apply hPrim fns ctx rank hidden p
      cases p with
      | coreOp _ => unfold stmtPureBy at h; exact h
      | pushBytes _ => rfl
    | seq s1 s2 ih1 ih2 =>
      intro hidden h
      simp only [stmtPureBy, Bool.and_eq_true] at h
      exact projPure_seq (ih1 hidden h.1) (ih2 hidden h.2)
    | ifNz t e iht ihe =>
      intro hidden h
      simp only [stmtPureBy, Bool.and_eq_true] at h
      exact projPure_ifNz (iht hidden h.1) (ihe hidden h.2)
    | whileNz c b ihc ihb =>
      intro hidden h
      simp only [stmtPureBy, Bool.and_eq_true] at h
      exact projPure_whileNz (ihc hidden h.1) (ihb hidden h.2)
    | callFn idx =>
      intro hidden h
      apply projPure_callFn
      intro fn hlt hget h'
      cases rank with
      | zero => exact absurd hlt (Nat.not_lt_zero _)
      | succ r =>
        simp only [stmtPureBy, hlt, ↓reduceIte, hget] at h
        exact ihRank idx hlt fn.body h' h

abbrev stmtWorldPure    := stmtPureBy isWorldPureCoreOp
abbrev stmtStoragePure  := stmtPureBy isStoragePureCoreOp
abbrev stmtTStoragePure := stmtPureBy isTStoragePureCoreOp

theorem stmtWorldPure_sound {fns ctx rank hidden stmt}
    (h : stmtWorldPure fns rank stmt = true) :
    EvmWorldPure fns ctx rank hidden stmt :=
  stmtPureBy_sound isWorldPureCoreOp (fun _ _ _ _ _ hp => prim_worldPure hp) fns ctx rank stmt hidden h

theorem stmtStoragePure_sound {fns ctx rank hidden stmt}
    (h : stmtStoragePure fns rank stmt = true) :
    EvmStoragePure fns ctx rank hidden stmt :=
  stmtPureBy_sound isStoragePureCoreOp (fun _ _ _ _ _ hp => prim_storagePure hp) fns ctx rank stmt hidden h

theorem stmtTStoragePure_sound {fns ctx rank hidden stmt}
    (h : stmtTStoragePure fns rank stmt = true) :
    EvmTStoragePure fns ctx rank hidden stmt :=
  stmtPureBy_sound isTStoragePureCoreOp (fun _ _ _ _ _ hp => prim_tstoragePure hp) fns ctx rank stmt hidden h

/-- **End-to-End Compiled View-Purity Theorem Directly Over `Jaune.Frame.run`:**
    Any compiled `EvmProg` whose `stmtWorldPure` holds NEVER mutates `world` when executed as raw
    bytecode inside `Jaune.Frame.run`! -/
theorem jaune_run_worldPure {prog : EvmProg} {code : ByteArray}
    (hComp : prog.compile = .ok code)
    (hPure : stmtWorldPure prog.fns prog.fns.size prog.main = true)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code)
    (s : Jaune.Frame.State) (hEmpty : s.machine.stack = []) :
    match Jaune.Frame.run ⟨0, ctx, s⟩ with
    | .ok e => (exitState e).world = s.world
    | .error _ => True := by
  have hObs := evmCompile_sound_jaune_exit prog code hComp ctx hCode s hEmpty
  have hSpec := stmtWorldPure_sound (ctx := ctx) (hidden := 0) hPure s
  unfold EvmProg.eval at hObs
  cases hRun : Jaune.Frame.run ⟨0, ctx, s⟩ with
  | error _ => trivial
  | ok e1 =>
    rw [hRun] at hObs
    cases hEv : evalStmt prog.fns ctx prog.fns.size prog.main 0 s with
    | cont s' =>
      rw [hEv] at hObs hSpec
      dsimp only [id] at hSpec
      dsimp only [Jaune.HaltOp.step, ExitObsEq] at hObs
      cases e1 with
      | finished _ s1 => exact hObs.2.world.trans hSpec
      | reverted _ _ => exact False.elim hObs
      | halted _ _ => exact False.elim hObs
    | halt res =>
      rw [hEv] at hObs hSpec
      dsimp only at hObs
      cases res with
      | error _ => cases e1 <;> exact False.elim hObs
      | ok e2 =>
        dsimp only [id] at hSpec
        cases e1 <;> cases e2 <;> try exact False.elim hObs
        all_goals exact hObs.2.world.trans hSpec

/-! ## 3. Exact `Jaune` Guard Theorems (Non-Payable & EIP-1153 `TSTORE` Reentrancy Mutex) -/

/-- Exact predicate asserting that a `Jaune` execution exit is a `REVERT` with the exact 4-byte
    Solidity custom error selector `abiSelectorLeftWord errSig` (or an earlier OOG/stack halt). -/
def IsRevertWithSelectorOrOog (errSig : String) : Except Jaune.Fault Jaune.Frame.Exit → Prop
  | .ok (.reverted out _) => out = (natToBytesBE 32 (abiSelectorLeftWord errSig).toNat).take 4
  | .ok (.halted _ _)     => True
  | _                     => False

/-- Exact predicate asserting an unconditional `REVERT` or exceptional halt (never `.finished`). -/
def IsRevertOrHalt : Except Jaune.Fault Jaune.Frame.Exit → Prop
  | .ok (.reverted _ _) => True
  | .ok (.halted _ _)   => True
  | _                   => False

/-- Exact predicate asserting an exceptional halt of the EVM, such as out of gas. It excludes `STOP` and
    `RETURN` (`.finished`), `REVERT` (`.reverted`), and every `Jaune.Fault`. For the part of a program
    that runs before its end: as the `R` of `hoare_to_jaune_run` it fails `hQ_stop` unless `Q` is never
    met, since a `main` that falls through ends in `.finished`. -/
def IsExceptionalHalt : Except Jaune.Fault Jaune.Frame.Exit → Prop
  | .ok (.halted _ _) => True
  | _ => False

theorem IsRevertOrHalt.of_obsEq {e₁ e₂} (h : ExitObsEq e₁ e₂) (h2 : IsRevertOrHalt e₂) :
    IsRevertOrHalt e₁ := by
  cases e₁ with
  | error _ =>
    cases e₂ with
    | error _ => exact False.elim h2
    | ok _ => exact False.elim h
  | ok x1 =>
    cases e₂ with
    | error _ => cases x1 <;> exact False.elim h
    | ok x2 =>
      cases x1 <;> cases x2 <;> first | exact False.elim h | exact h2

theorem IsRevertWithSelectorOrOog.of_obsEq {sig e₁ e₂} (h : ExitObsEq e₁ e₂)
    (h2 : IsRevertWithSelectorOrOog sig e₂) :
    IsRevertWithSelectorOrOog sig e₁ := by
  cases e₁ with
  | error _ =>
    cases e₂ with
    | error _ => exact False.elim h2
    | ok _ => exact False.elim h
  | ok x1 =>
    cases e₂ with
    | error _ => cases x1 <;> exact False.elim h
    | ok x2 =>
      cases x1 <;> cases x2 <;> first | exact False.elim h | exact h2 | (rcases h with ⟨rfl, _⟩; exact h2)

/-- `revertErr errSig` ALWAYS halts with `IsRevertOrHalt` from every state. -/
theorem revertErr_halts (fns : Array EvmFn) (ctx : Jaune.CallContext) (rank hidden : Nat)
    (errSig : String) :
    EvmHaltsWhen fns ctx rank hidden (fun _ => True) IsRevertOrHalt (revertErr errSig) := by
  intro s _
  unfold revertErr seqList
  have hAux : ∀ (pre : EvmStmt) (s0 : Jaune.Frame.State),
      (∀ t, match evalStmt fns ctx rank pre hidden t with
            | .cont _ => True
            | .halt out => IsRevertOrHalt out) →
      match evalStmt fns ctx rank (.seq pre (.halt .revertOp)) hidden s0 with
      | .cont _ => False
      | .halt out => IsRevertOrHalt out := by
    intro pre s0 hPre
    unfold evalStmt
    have hp := hPre s0
    cases hEv : evalStmt fns ctx rank pre hidden s0 with
    | halt out => rw [hEv] at hp; exact hp
    | cont t =>
      unfold evalStmt
      dsimp only [evalHaltOp, Jaune.HaltOp.step, Jaune.Frame.Exit.catchHalt, bind, Except.bind, pure, Except.pure]
      cases Jaune.Frame.State.popToNat (padHiddenStack hidden t) with
      | error e => rcases e with ⟨_, _⟩; simp [IsRevertOrHalt]
      | ok p1 =>
        dsimp only
        cases Jaune.Frame.State.popToNat p1.2 with
        | error e => rcases e with ⟨_, _⟩; simp [IsRevertOrHalt]
        | ok p2 =>
          dsimp only
          cases p2.2.chargeGas (p2.2.memoryExpansionCost [(p1.1, p2.1)]) with
          | error e => rcases e with ⟨_, _⟩; simp [IsRevertOrHalt]
          | ok _ => simp [IsRevertOrHalt]
  have hOfHalt : ∀ (pc : Nat) (r : Except (Jaune.ExceptionalHalt × Jaune.Frame.State) Jaune.Frame.State)
      (kSpawn : Jaune.Frame → Jaune.Pending → Nat → StmtResult),
      match (match (match Jaune.Step.ofHalt pc r with
        | .exit e => StmtResult.halt (.ok e)
        | .next _ s' => StmtResult.cont s'
        | .spawn child pending p => kSpawn child pending p) with
        | .halt res => StmtResult.halt res
        | .cont s' => StmtResult.cont (stripHiddenStack hidden s')) with
      | .cont _ => True
      | .halt out => IsRevertOrHalt out := by
    intro pc r kSpawn
    cases r with
    | error e => rcases e with ⟨_, _⟩; simp [Jaune.Step.ofHalt, IsRevertOrHalt]
    | ok _ => simp [Jaune.Step.ofHalt]
  have hNonSpawn : ∀ (p : PrimOp) (hNS : match primOpToNextOp p with | some (.message _) => False | _ => True) (t : Jaune.Frame.State),
      match evalStmt fns ctx rank (.prim p) hidden t with
      | .cont _ => True
      | .halt out => IsRevertOrHalt out := by
    intro p hNS t
    unfold evalStmt evalPrimOp
    cases hp : primOpToNextOp p with
    | none => trivial
    | some n =>
      rw [hp] at hNS
      unfold runNextOpJaune Jaune.NextOp.step
      cases n with
      | message _ => exact False.elim hNS
      | push _ _ => dsimp only; exact hOfHalt _ _ _
      | plain _ => dsimp only; exact hOfHalt _ _ _
      | dupn _ => dsimp only; exact hOfHalt _ _ _
      | swapn _ => dsimp only; exact hOfHalt _ _ _
      | exchange _ => dsimp only; exact hOfHalt _ _ _
  have hSeqNoFault : ∀ (a b : EvmStmt),
      (∀ t, match evalStmt fns ctx rank a hidden t with | .cont _ => True | .halt out => IsRevertOrHalt out) →
      (∀ t, match evalStmt fns ctx rank b hidden t with | .cont _ => True | .halt out => IsRevertOrHalt out) →
      ∀ t, match evalStmt fns ctx rank (.seq a b) hidden t with | .cont _ => True | .halt out => IsRevertOrHalt out := by
    intro a b ha hb t
    unfold evalStmt
    have h1 := ha t
    cases hEv : evalStmt fns ctx rank a hidden t with
    | halt out => rw [hEv] at h1; exact h1
    | cont t' => exact hb t'
  have hReassoc : ∀ (a b c d : EvmStmt) (t : Jaune.Frame.State),
      evalStmt fns ctx rank (.seq a (.seq b (.seq c d))) hidden t =
        evalStmt fns ctx rank (.seq (.seq (.seq a b) c) d) hidden t := by
    intro a b c d t
    cases h1 : evalStmt fns ctx rank a hidden t with
    | halt _ => simp [evalStmt, h1]
    | cont t1 =>
      cases h2 : evalStmt fns ctx rank b hidden t1 with
      | halt _ => simp [evalStmt, h1, h2]
      | cont t2 =>
        cases h3 : evalStmt fns ctx rank c hidden t2 <;> simp [evalStmt, h1, h2, h3]
  change match evalStmt fns ctx rank
      (.seq (mstore (pushNat 0x0e00) (pushWord (abiSelectorLeftWord errSig)))
        (.seq (pushNat 4) (.seq (pushNat 0x0e00) (.halt .revertOp)))) hidden s with
    | .cont _ => False | .halt out => IsRevertOrHalt out
  rw [hReassoc]
  apply hAux
  intro t
  have hP1 : ∀ (w : Word), ∀ x, match evalStmt fns ctx rank (pushWord w) hidden x with | .cont _ => True | .halt out => IsRevertOrHalt out := by
    intro w x; unfold pushWord
    by_cases hw : (w == 0#256) = true
    · simp only [hw, ↓reduceIte]
      exact hNonSpawn (.coreOp 0x5f) (by
        have : primOpToNextOp (.coreOp 0x5f) = some (.push [] (by decide)) := rfl
        rw [this]; trivial) x
    · simp only [hw, Bool.false_eq_true, ↓reduceIte]
      exact hNonSpawn _ (by
        dsimp only [primOpToNextOp]
        by_cases hLen : 1 ≤ (natToBytesBE (Nat.min 32 (pushWord.byteWidth 32 w.toNat)) w.toNat).length ∧
            (natToBytesBE (Nat.min 32 (pushWord.byteWidth 32 w.toNat)) w.toNat).length ≤ 32
        · simp [hLen]
        · simp [hLen]) x
  have hMst : ∀ x, match evalStmt fns ctx rank (mstore (pushNat 0x0e00) (pushWord (abiSelectorLeftWord errSig))) hidden x with
      | .cont _ => True | .halt out => IsRevertOrHalt out :=
    hSeqNoFault _ _ (hP1 _) (hSeqNoFault _ _ (hP1 _) (hNonSpawn (.coreOp 0x52) (by
      have : primOpToNextOp (.coreOp 0x52) = some (.plain .mstore) := by decide
      rw [this]; trivial)))
  exact hSeqNoFault _ _ (hSeqNoFault _ _ hMst (hP1 _)) (hP1 _) t

/-- **Non-Payable Guard Soundness Directly Over `Jaune`:**
    Whenever `ctx.value ≠ 0` (`msg.value > 0`), `require (eIsZero eCallvalue) errSig`
    UNCONDITIONALLY reverts/halts (`IsRevertOrHalt`) — it can NEVER fall through to any
    subsequent contract logic! -/
theorem requireNonPayable_halts_on_value (fns : Array EvmFn) (ctx : Jaune.CallContext)
    (rank hidden : Nat) (errSig : String) (hVal : ctx.value ≠ 0) :
    EvmHaltsWhen fns ctx rank hidden (fun _ => True) IsRevertOrHalt
      (require (eIsZero eCallvalue) errSig) := by
  intro s _
  unfold require unlessDo eIsZero unOp eCallvalue
  simp only [evalStmt, evalPrimOp]
  have hCvDec : primOpToNextOp (.coreOp 0x34) = some (.plain .callvalue) := by decide
  rw [hCvDec]
  unfold runNextOpJaune Jaune.NextOp.step Jaune.PlainOp.step Jaune.PlainOp.stepCore
    Jaune.PlainOp.family Jaune.Family.step Jaune.WordRow.step Jaune.WordRow.context
    Jaune.Frame.State.liftMachine Jaune.Step.ofHalt
  simp only [bind, Except.bind, pure, Except.pure, Jaune.Machine.popWords, ↓reduceIte]
  cases hc1 : (padHiddenStack hidden s).machine.chargeGas Jaune.Gas.base with
  | error e => rcases e with ⟨_, _⟩; trivial
  | ok m1 =>
    dsimp only
    cases hp1 : m1.push ctx.value with
    | error e => rcases e with ⟨_, _⟩; trivial
    | ok m2 =>
      -- `m2.stack = ctx.value :: (s.machine.stack ++ replicate hidden 0)`
      have hm2Stk : m2.stack = ctx.value :: (s.machine.stack ++ List.replicate hidden 0) := by
        unfold Jaune.Machine.push at hp1
        by_cases hRoom : m1.stack.length < 1024
        · simp only [hRoom, ↓reduceIte, Except.ok.injEq] at hp1
          subst hp1
          have hm1Stk : m1.stack = s.machine.stack ++ List.replicate hidden 0 := by
            unfold Jaune.Machine.chargeGas at hc1
            cases hsub : Jaune.safeSub (padHiddenStack hidden s).machine.gasLeft Jaune.Gas.base with
            | none => rw [hsub] at hc1; cases hc1
            | some _ => rw [hsub] at hc1; injection hc1 with hm1; subst hm1; rfl
          exact congrArg (ctx.value :: ·) hm1Stk
        · simp only [hRoom, ↓reduceIte] at hp1; cases hp1
      dsimp only
      -- Step 2: ISZERO pops `ctx.value ≠ 0` and pushes `0`!
      have hIzDec : primOpToNextOp (.coreOp 0x15) = some (.plain .iszero) := by decide
      rw [hIzDec]
      have hPad2 : (padHiddenStack hidden (stripHiddenStack hidden ((padHiddenStack hidden s).withMachine m2))).machine.stack =
          ctx.value :: (s.machine.stack ++ List.replicate hidden 0) := by
        unfold padHiddenStack stripHiddenStack
        simp only [setStateStack_setStateStack, setStateStack_stack, Jaune.Frame.State.withMachine, hm2Stk,
          List.length_cons, List.length_append, List.length_replicate]
        have hSub : s.machine.stack.length + hidden + 1 - hidden = s.machine.stack.length + 1 := by omega
        rw [hSub, show ctx.value :: (s.machine.stack ++ List.replicate hidden 0) =
          (ctx.value :: s.machine.stack) ++ List.replicate hidden 0 from rfl,
          show s.machine.stack.length + 1 = (ctx.value :: s.machine.stack).length from rfl,
          List.take_left]
      have hIzEq0 : Jaune.U256.eqCheck ctx.value 0 = 0 := by
        unfold Jaune.U256.eqCheck
        simp [hVal]
      -- Now trace ISZERO -> glue ISZERO (0 -> 1 ≠ 0) -> PUSH2 -> JUMPI (taken!) -> JUMPDEST -> revertErr!
      simp only [Jaune.WordRow.unary, Jaune.Machine.pop, hPad2, hIzEq0, ↓reduceIte]
      cases hc2 : ({ (padHiddenStack hidden (stripHiddenStack hidden ((padHiddenStack hidden s).withMachine m2))).machine with
          stack := s.machine.stack ++ List.replicate hidden 0 }).chargeGas Jaune.Gas.veryLow with
      | error e => rcases e with ⟨_, _⟩; trivial
      | ok m3 =>
        dsimp only
        cases hp2 : m3.push 0 with
        | error e => rcases e with ⟨_, _⟩; trivial
        | ok m4 =>
          have hm4Stk : m4.stack = 0 :: (s.machine.stack ++ List.replicate hidden 0) := by
            unfold Jaune.Machine.push at hp2
            by_cases hRoom : m3.stack.length < 1024
            · simp only [hRoom, ↓reduceIte, Except.ok.injEq] at hp2
              subst hp2
              have hm3Stk : m3.stack = s.machine.stack ++ List.replicate hidden 0 := by
                unfold Jaune.Machine.chargeGas at hc2
                cases hsub : Jaune.safeSub _ Jaune.Gas.veryLow with
                | none => rw [hsub] at hc2; cases hc2
                | some _ => rw [hsub] at hc2; injection hc2 with hm3; subst hm3; rfl
              exact congrArg (0 :: ·) hm3Stk
            · simp only [hRoom, ↓reduceIte] at hp2; cases hp2
          dsimp only
          -- Glue ISZERO on `0` produces `1 ≠ 0`!
          have hPad3 : (padHiddenStack hidden (stripHiddenStack hidden ((padHiddenStack hidden (stripHiddenStack hidden ((padHiddenStack hidden s).withMachine m2))).withMachine m4))).machine.stack =
              0 :: (s.machine.stack ++ List.replicate hidden 0) := by
            unfold padHiddenStack stripHiddenStack
            simp only [setStateStack_setStateStack, setStateStack_stack, Jaune.Frame.State.withMachine, hm4Stk,
              List.length_cons, List.length_append, List.length_replicate]
            have hSub : s.machine.stack.length + hidden + 1 - hidden = s.machine.stack.length + 1 := by omega
            rw [hSub, show (0 : Jaune.U256) :: (s.machine.stack ++ List.replicate hidden 0) =
              (0 :: s.machine.stack) ++ List.replicate hidden 0 from rfl,
              show s.machine.stack.length + 1 = ((0 : Jaune.U256) :: s.machine.stack).length from rfl,
              List.take_left]
          unfold stepGlueIszero Jaune.PlainOp.stepCore Jaune.PlainOp.family Jaune.Family.step
            Jaune.WordRow.step Jaune.WordRow.unary Jaune.Frame.State.liftMachine
          simp only [bind, Except.bind, Jaune.Machine.popWords, Jaune.Machine.pop,
            hPad3, ↓reduceIte]
          let mGlue := (padHiddenStack hidden (stripHiddenStack hidden ((padHiddenStack hidden (stripHiddenStack hidden ((padHiddenStack hidden s).withMachine m2))).withMachine m4))).machine
          cases hc3 : ({ mGlue with stack := s.machine.stack ++ List.replicate hidden 0 }).chargeGas Jaune.Gas.veryLow with
          | error e => rcases e with ⟨_, _⟩; trivial
          | ok m5 =>
            dsimp only
            cases hp3 : m5.push (Jaune.U256.eqCheck 0 0) with
            | error e => rcases e with ⟨_, _⟩; trivial
            | ok m6 =>
              have hm6Stk : m6.stack = 1 :: (s.machine.stack ++ List.replicate hidden 0) := by
                have hEq1 : Jaune.U256.eqCheck 0 0 = 1 := rfl
                rw [hEq1] at hp3
                unfold Jaune.Machine.push at hp3
                by_cases hRoom : m5.stack.length < 1024
                · simp only [hRoom, ↓reduceIte, Except.ok.injEq] at hp3
                  subst hp3
                  have hm5Stk : m5.stack = s.machine.stack ++ List.replicate hidden 0 := by
                    unfold Jaune.Machine.chargeGas at hc3
                    cases hsub : Jaune.safeSub _ Jaune.Gas.veryLow with
                    | none => rw [hsub] at hc3; cases hc3
                    | some _ => rw [hsub] at hc3; injection hc3 with hm5; subst hm5; rfl
                  exact congrArg (1 :: ·) hm5Stk
                · simp only [hRoom, ↓reduceIte] at hp3; cases hp3
              dsimp only
              unfold stepGluePush2
              cases hc4 : Jaune.Frame.State.chargeGas Jaune.Gas.veryLow _ with
              | error e => rcases e with ⟨_, _⟩; trivial
              | ok sP1 =>
                dsimp only
                cases hp4 : sP1.push 0 with
                | error e => rcases e with ⟨_, _⟩; trivial
                | ok sP2 =>
                  have hsP2Stk : sP2.machine.stack = 0 :: 1 :: (s.machine.stack ++ List.replicate hidden 0) := by
                    have hsP1Stk : sP1.machine.stack = 1 :: (s.machine.stack ++ List.replicate hidden 0) := by
                      unfold Jaune.Frame.State.chargeGas Jaune.Frame.State.liftMachine Jaune.Machine.chargeGas at hc4
                      cases hsub : Jaune.safeSub _ Jaune.Gas.veryLow with
                      | none => rw [hsub] at hc4; cases hc4
                      | some _ => rw [hsub] at hc4; injection hc4 with hEq; subst hEq; exact hm6Stk
                    unfold Jaune.Frame.State.push Jaune.Frame.State.liftMachine Jaune.Machine.push at hp4
                    by_cases hRoom : sP1.machine.stack.length < 1024
                    · simp only [hRoom, ↓reduceIte, Except.ok.injEq] at hp4
                      subst hp4; exact congrArg (0 :: ·) hsP1Stk
                    · simp only [hRoom, ↓reduceIte] at hp4; cases hp4
                  dsimp only
                  unfold stepGlueJumpi Jaune.Frame.State.pop Jaune.Frame.State.liftMachineValue Jaune.Machine.pop
                  simp only [hsP2Stk, Jaune.Frame.State.withMachine]
                  cases hc5 : Jaune.Frame.State.chargeGas Jaune.Gas.high _ with
                  | error e => rcases e with ⟨_, _⟩; trivial
                  | ok sJi =>
                    have hOneNe0 : (1 : Jaune.U256) ≠ 0 := by decide
                    simp only [hOneNe0, ↓reduceIte]
                    unfold stepGlueJumpdest
                    cases hJd : Jaune.Frame.State.chargeGas Jaune.Gas.jumpdest sJi with
                    | error e => rcases e with ⟨_, _⟩; trivial
                    | ok sE0 =>
                      dsimp only
                      have hRev := revertErr_halts fns ctx rank hidden errSig (stripHiddenStack hidden sE0) trivial
                      cases hEvR : evalStmt fns ctx rank (revertErr errSig) hidden (stripHiddenStack hidden sE0) with
                      | cont _ => rw [hEvR] at hRev; exact False.elim hRev
                      | halt out => rw [hEvR] at hRev; exact hRev

/-- **EIP-1153 `TSTORE` Reentrancy Mutex Guard Soundness Directly Over `Jaune`:**
    Whenever transient slot `tslot` is already non-zero (`(s.world.transientStorage.getD ctx.recipient .empty).get tslot ≠ 0`),
    `require (eIsZero (eTload (pushNat tslot))) errSig` UNCONDITIONALLY halts/reverts (`IsRevertOrHalt`),
    guaranteeing any re-entrant call into `vWithOuterMutex` or `vWithSettleMutex` is blocked before
    entering the protected body! -/
theorem requireTMutexZero_halts_when_locked (fns : Array EvmFn) (ctx : Jaune.CallContext)
    (rank hidden : Nat) (tslot : Nat) (hSmall : tslot < 256) (hPos : 0 < tslot) (errSig : String) :
    EvmHaltsWhen fns ctx rank hidden
      (fun s => (s.world.transientStorage.getD ctx.recipient .empty).get (Jaune.Nat.toU256 tslot) ≠ 0)
      IsRevertOrHalt
      (require (eIsZero (eTload (pushNat tslot))) errSig) := by
  intro s hLocked
  unfold require unlessDo eIsZero eTload unOp pushNat pushWord evalStmt
  have hSlotNe0 : BitVec.ofNat 256 tslot ≠ 0#256 := by
    intro hEq
    have hVal := congrArg BitVec.toNat hEq
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : tslot < 2 ^ 256), BitVec.toNat_ofNat] at hVal
    omega
  have hBeqFalse : (BitVec.ofNat 256 tslot == 0#256) = false := beq_false_of_ne hSlotNe0
  simp only [hBeqFalse, Bool.false_eq_true, ↓reduceIte]
  have hPushByte : (Nat.min 32 (pushWord.byteWidth 32 (BitVec.ofNat 256 tslot).toNat)) = 1 := by
    have hMod : (BitVec.ofNat 256 tslot).toNat = tslot := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : tslot < 2 ^ 256)]
    rw [hMod]
    unfold pushWord.byteWidth
    simp [hSmall]
  have hNatBytes : natToBytesBE 1 (BitVec.ofNat 256 tslot).toNat = [UInt8.ofNat tslot] := by
    have hMod : (BitVec.ofNat 256 tslot).toNat = tslot := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : tslot < 2 ^ 256)]
    rw [hMod]
    unfold natToBytesBE
    simp only [natToBytesBE.go, Nat.mod_eq_of_lt hSmall]
  rw [hPushByte, hNatBytes]
  -- Step 1: PUSH1 tslot
  simp only [evalStmt, evalPrimOp]
  have hP1Dec : primOpToNextOp (.pushBytes [UInt8.ofNat tslot]) = some (.push [UInt8.ofNat tslot] (by simp)) := by
    simp [primOpToNextOp]
  rw [hP1Dec]
  unfold runNextOpJaune Jaune.NextOp.step Jaune.Family.step Jaune.WordRow.step Jaune.NextOp.pushRow
    Jaune.Frame.State.liftMachine Jaune.Step.ofHalt
  simp only [List.isEmpty_cons, Bool.not_false, Bool.true_or, Bool.false_eq_true, ↓reduceIte,
    bind, Except.bind, Jaune.Machine.popWords]
  cases hc1 : (padHiddenStack hidden s).machine.chargeGas Jaune.Gas.veryLow with
  | error e => rcases e with ⟨_, _⟩; trivial
  | ok m1 =>
    dsimp only
    cases hp1 : m1.push (Jaune.Bytes.toU256 [UInt8.ofNat tslot]) with
    | error e => rcases e with ⟨_, _⟩; trivial
    | ok m2 =>
      have hByteVal : Jaune.Bytes.toU256 [UInt8.ofNat tslot] = Jaune.Nat.toU256 tslot := by
        have hZero := Jaune.Bytes.toU256_zero_cons [UInt8.ofNat tslot]
        rw [← hZero]
        have hP2 := encodePush2_decode_u256 (by omega : tslot < 65536)
        have hDiv : tslot / 256 = 0 := Nat.div_eq_of_lt hSmall
        have hMod2 : tslot % 256 = tslot := Nat.mod_eq_of_lt hSmall
        simpa [hDiv, hMod2] using hP2
      rw [hByteVal] at hp1
      have hm2Stk : m2.stack = Jaune.Nat.toU256 tslot :: (s.machine.stack ++ List.replicate hidden 0) := by
        unfold Jaune.Machine.push at hp1
        by_cases hRoom : m1.stack.length < 1024
        · simp only [hRoom, ↓reduceIte, Except.ok.injEq] at hp1
          subst hp1
          have hm1Stk : m1.stack = s.machine.stack ++ List.replicate hidden 0 := by
            unfold Jaune.Machine.chargeGas at hc1
            cases hsub : Jaune.safeSub (padHiddenStack hidden s).machine.gasLeft Jaune.Gas.veryLow with
            | none => rw [hsub] at hc1; cases hc1
            | some _ => rw [hsub] at hc1; injection hc1 with hm1; subst hm1; rfl
          exact congrArg (Jaune.Nat.toU256 tslot :: ·) hm1Stk
        · simp only [hRoom, ↓reduceIte] at hp1; cases hp1
      dsimp only
      -- Step 2: TLOAD reads `val ≠ 0` from `s.world.transientStorage`!
      have hTlDec : primOpToNextOp (.coreOp 0x5c) = some (.plain .tload) := by decide
      rw [hTlDec]
      have hPad2 : (padHiddenStack hidden (stripHiddenStack hidden ((padHiddenStack hidden s).withMachine m2))).machine.stack =
          Jaune.Nat.toU256 tslot :: (s.machine.stack ++ List.replicate hidden 0) := by
        unfold padHiddenStack stripHiddenStack
        simp only [setStateStack_setStateStack, setStateStack_stack, Jaune.Frame.State.withMachine, hm2Stk,
          List.length_cons, List.length_append, List.length_replicate]
        have hSub : s.machine.stack.length + hidden + 1 - hidden = s.machine.stack.length + 1 := by omega
        rw [hSub, show Jaune.Nat.toU256 tslot :: (s.machine.stack ++ List.replicate hidden 0) =
          (Jaune.Nat.toU256 tslot :: s.machine.stack) ++ List.replicate hidden 0 from rfl,
          show s.machine.stack.length + 1 = (Jaune.Nat.toU256 tslot :: s.machine.stack).length from rfl,
          List.take_left]
      simp only [Jaune.PlainOp.step, Jaune.PlainOp.stepCore,
        Jaune.PlainOp.family, Jaune.Family.step, Jaune.Frame.State.liftRead, Jaune.ReadRow.step,
        Jaune.ReadTarget.pop, Jaune.ReadPrice.quote, Jaune.ReadResult.finish, Jaune.ReadTarget.readKey,
        Jaune.Machine.pop, hPad2]
      by_cases hAv : (!ctx.block.rules.opcodes.transient) = true
      · simp only [hAv, ↓reduceIte]; trivial
      · simp only [hAv, Bool.false_eq_true, ↓reduceIte]
        let mTload := (padHiddenStack hidden (stripHiddenStack hidden ((padHiddenStack hidden s).withMachine m2))).machine
        cases hc2 : ({ mTload with stack := s.machine.stack ++ List.replicate hidden 0 }).chargeGas Jaune.Gas.warmStorageReadCost with
        | error e => rcases e with ⟨_, _⟩; trivial
        | ok m3 =>
          dsimp only
          let lockVal := (s.world.transientStorage.getD ctx.recipient .empty).get (Jaune.Nat.toU256 tslot)
          have hReadEq : ((padHiddenStack hidden (stripHiddenStack hidden ((padHiddenStack hidden s).withMachine m2))).readView.world.transientStorage.getD ctx.recipient .empty).get (Jaune.Nat.toU256 tslot) = lockVal := rfl
          rw [hReadEq]
          cases hp2 : m3.push lockVal with
          | error e => rcases e with ⟨_, _⟩; trivial
          | ok m4 =>
            have hm4Stk : m4.stack = lockVal :: (s.machine.stack ++ List.replicate hidden 0) := by
              unfold Jaune.Machine.push at hp2
              by_cases hRoom : m3.stack.length < 1024
              · simp only [hRoom, ↓reduceIte, Except.ok.injEq] at hp2
                subst hp2
                have hm3Stk : m3.stack = s.machine.stack ++ List.replicate hidden 0 := by
                  unfold Jaune.Machine.chargeGas at hc2
                  cases hsub : Jaune.safeSub _ Jaune.Gas.warmStorageReadCost with
                  | none => rw [hsub] at hc2; cases hc2
                  | some _ => rw [hsub] at hc2; injection hc2 with hm3; subst hm3; rfl
                exact congrArg (lockVal :: ·) hm3Stk
              · simp only [hRoom, ↓reduceIte] at hp2; cases hp2
            dsimp only
            -- Step 3: ISZERO on `lockVal ≠ 0` pushes `0`, then glue ISZERO pushes `1`, jumping to `revertErr`!
            have hIzDec : primOpToNextOp (.coreOp 0x15) = some (.plain .iszero) := by decide
            rw [hIzDec]
            have hPad3 : (padHiddenStack hidden (stripHiddenStack hidden (((padHiddenStack hidden (stripHiddenStack hidden ((padHiddenStack hidden s).withMachine m2))).withMachine m4).applyReadTouch ctx.block.rules {}))).machine.stack =
                lockVal :: (s.machine.stack ++ List.replicate hidden 0) := by
              unfold padHiddenStack stripHiddenStack
              simp only [setStateStack_setStateStack, setStateStack_stack, Jaune.Frame.State.applyReadTouch,
                Jaune.Frame.State.withMachine, hm4Stk, List.length_cons, List.length_append, List.length_replicate]
              have hSub : s.machine.stack.length + hidden + 1 - hidden = s.machine.stack.length + 1 := by omega
              rw [hSub, show lockVal :: (s.machine.stack ++ List.replicate hidden 0) =
                (lockVal :: s.machine.stack) ++ List.replicate hidden 0 from rfl,
                show s.machine.stack.length + 1 = (lockVal :: s.machine.stack).length from rfl,
                List.take_left]
            have hIzEq0 : Jaune.U256.eqCheck lockVal 0 = 0 := by
              unfold Jaune.U256.eqCheck; simp [lockVal, hLocked]
            simp only [Jaune.WordRow.step, Jaune.WordRow.unary, Jaune.Frame.State.liftMachine,
              bind, Except.bind, Jaune.Machine.popWords, Jaune.Machine.pop, hPad3, hIzEq0, ↓reduceIte]
            let mIz := (padHiddenStack hidden (stripHiddenStack hidden (((padHiddenStack hidden (stripHiddenStack hidden ((padHiddenStack hidden s).withMachine m2))).withMachine m4).applyReadTouch ctx.block.rules {}))).machine
            cases hc3 : ({ mIz with stack := s.machine.stack ++ List.replicate hidden 0 }).chargeGas Jaune.Gas.veryLow with
            | error e => rcases e with ⟨_, _⟩; trivial
            | ok m5 =>
              dsimp only
              cases hp3 : m5.push 0 with
              | error e => rcases e with ⟨_, _⟩; trivial
              | ok m6 =>
                have hm6Stk : m6.stack = 0 :: (s.machine.stack ++ List.replicate hidden 0) := by
                  unfold Jaune.Machine.push at hp3
                  by_cases hRoom : m5.stack.length < 1024
                  · simp only [hRoom, ↓reduceIte, Except.ok.injEq] at hp3
                    subst hp3
                    have hm5Stk : m5.stack = s.machine.stack ++ List.replicate hidden 0 := by
                      unfold Jaune.Machine.chargeGas at hc3
                      cases hsub : Jaune.safeSub _ Jaune.Gas.veryLow with
                      | none => rw [hsub] at hc3; cases hc3
                      | some _ => rw [hsub] at hc3; injection hc3 with hm5; subst hm5; rfl
                    exact congrArg (0 :: ·) hm5Stk
                  · simp only [hRoom, ↓reduceIte] at hp3; cases hp3
                dsimp only
                have hPad4 : (padHiddenStack hidden (stripHiddenStack hidden ((padHiddenStack hidden (stripHiddenStack hidden (((padHiddenStack hidden (stripHiddenStack hidden ((padHiddenStack hidden s).withMachine m2))).withMachine m4).applyReadTouch ctx.block.rules {}))).withMachine m6))).machine.stack =
                    0 :: (s.machine.stack ++ List.replicate hidden 0) := by
                  unfold padHiddenStack stripHiddenStack
                  simp only [setStateStack_setStateStack, setStateStack_stack, Jaune.Frame.State.withMachine,
                    hm6Stk, List.length_cons, List.length_append, List.length_replicate]
                  have hSub : s.machine.stack.length + hidden + 1 - hidden = s.machine.stack.length + 1 := by omega
                  rw [hSub, show (0 : Jaune.U256) :: (s.machine.stack ++ List.replicate hidden 0) =
                    (0 :: s.machine.stack) ++ List.replicate hidden 0 from rfl,
                    show s.machine.stack.length + 1 = ((0 : Jaune.U256) :: s.machine.stack).length from rfl,
                    List.take_left]
                unfold stepGlueIszero Jaune.PlainOp.stepCore Jaune.PlainOp.family Jaune.Family.step
                  Jaune.WordRow.step Jaune.WordRow.unary Jaune.Frame.State.liftMachine
                simp only [bind, Except.bind, Jaune.Machine.popWords, Jaune.Machine.pop,
                  hPad4, ↓reduceIte]
                let mGlue2 := (padHiddenStack hidden (stripHiddenStack hidden ((padHiddenStack hidden (stripHiddenStack hidden (((padHiddenStack hidden (stripHiddenStack hidden ((padHiddenStack hidden s).withMachine m2))).withMachine m4).applyReadTouch ctx.block.rules {}))).withMachine m6))).machine
                cases hc4 : ({ mGlue2 with stack := s.machine.stack ++ List.replicate hidden 0 }).chargeGas Jaune.Gas.veryLow with
                | error e => rcases e with ⟨_, _⟩; trivial
                | ok m7 =>
                  dsimp only
                  cases hp4 : m7.push (Jaune.U256.eqCheck 0 0) with
                  | error e => rcases e with ⟨_, _⟩; trivial
                  | ok m8 =>
                    have hm8Stk : m8.stack = 1 :: (s.machine.stack ++ List.replicate hidden 0) := by
                      have hEq1 : Jaune.U256.eqCheck 0 0 = 1 := rfl
                      rw [hEq1] at hp4
                      unfold Jaune.Machine.push at hp4
                      by_cases hRoom : m7.stack.length < 1024
                      · simp only [hRoom, ↓reduceIte, Except.ok.injEq] at hp4
                        subst hp4
                        have hm7Stk : m7.stack = s.machine.stack ++ List.replicate hidden 0 := by
                          unfold Jaune.Machine.chargeGas at hc4
                          cases hsub : Jaune.safeSub _ Jaune.Gas.veryLow with
                          | none => rw [hsub] at hc4; cases hc4
                          | some _ => rw [hsub] at hc4; injection hc4 with hm7; subst hm7; rfl
                        exact congrArg (1 :: ·) hm7Stk
                      · simp only [hRoom, ↓reduceIte] at hp4; cases hp4
                    dsimp only
                    unfold stepGluePush2
                    cases hc5 : Jaune.Frame.State.chargeGas Jaune.Gas.veryLow _ with
                    | error e => rcases e with ⟨_, _⟩; trivial
                    | ok sP1 =>
                      dsimp only
                      cases hp5 : sP1.push 0 with
                      | error e => rcases e with ⟨_, _⟩; trivial
                      | ok sP2 =>
                        have hsP2Stk : sP2.machine.stack = 0 :: 1 :: (s.machine.stack ++ List.replicate hidden 0) := by
                          have hsP1Stk : sP1.machine.stack = 1 :: (s.machine.stack ++ List.replicate hidden 0) := by
                            unfold Jaune.Frame.State.chargeGas Jaune.Frame.State.liftMachine Jaune.Machine.chargeGas at hc5
                            cases hsub : Jaune.safeSub _ Jaune.Gas.veryLow with
                            | none => rw [hsub] at hc5; cases hc5
                            | some _ => rw [hsub] at hc5; injection hc5 with hEq; subst hEq; exact hm8Stk
                          unfold Jaune.Frame.State.push Jaune.Frame.State.liftMachine Jaune.Machine.push at hp5
                          by_cases hRoom : sP1.machine.stack.length < 1024
                          · simp only [hRoom, ↓reduceIte, Except.ok.injEq] at hp5
                            subst hp5; exact congrArg (0 :: ·) hsP1Stk
                          · simp only [hRoom, ↓reduceIte] at hp5; cases hp5
                        dsimp only
                        unfold stepGlueJumpi Jaune.Frame.State.pop Jaune.Frame.State.liftMachineValue Jaune.Machine.pop
                        simp only [hsP2Stk, Jaune.Frame.State.withMachine]
                        cases hc6 : Jaune.Frame.State.chargeGas Jaune.Gas.high _ with
                        | error e => rcases e with ⟨_, _⟩; trivial
                        | ok sJi =>
                          have hOneNe0 : (1 : Jaune.U256) ≠ 0 := by decide
                          simp only [hOneNe0, ↓reduceIte]
                          unfold stepGlueJumpdest
                          cases hJd : Jaune.Frame.State.chargeGas Jaune.Gas.jumpdest sJi with
                          | error e => rcases e with ⟨_, _⟩; trivial
                          | ok sE0 =>
                            dsimp only
                            have hRev := revertErr_halts fns ctx rank hidden errSig (stripHiddenStack hidden sE0) trivial
                            cases hEvR : evalStmt fns ctx rank (revertErr errSig) hidden (stripHiddenStack hidden sE0) with
                            | cont _ => rw [hEvR] at hRev; exact False.elim hRev
                            | halt out => rw [hEvR] at hRev; exact hRev

/-! ### Overflow-Sentinel Frame & Halt Preservation (`W5_08 #2`) -/

theorem allocatorOverflowSentinel_worldPure {fns : Array EvmFn} {ctx : Jaune.CallContext}
    {rank hidden : Nat} :
    EvmWorldPure fns ctx rank hidden Elab.allocatorOverflowSentinel := by
  intro s
  have hNone : primOpToNextOp (.coreOp 0xfe) = none := by decide
  simp [Elab.allocatorOverflowSentinel, evalStmt, evalPrimOp, hNone, exitState,
    padHiddenStack, setStateStack]

theorem allocatorOverflowSentinel_halts {fns : Array EvmFn} {ctx : Jaune.CallContext}
    {rank hidden : Nat} {P : Jaune.Frame.State → Prop} :
    EvmHaltsWhen fns ctx rank hidden P IsRevertOrHalt Elab.allocatorOverflowSentinel := by
  intro s _
  have hNone : primOpToNextOp (.coreOp 0xfe) = none := by decide
  simp [Elab.allocatorOverflowSentinel, evalStmt, evalPrimOp, hNone, IsRevertOrHalt]

theorem ite_worldPure_sentinel {fns : Array EvmFn} {ctx : Jaune.CallContext}
    {rank hidden : Nat} {c : Bool} {s1 : EvmStmt}
    (h1 : EvmWorldPure fns ctx rank hidden s1) :
    EvmWorldPure fns ctx rank hidden (if c = true then s1 else Elab.allocatorOverflowSentinel) := by
  cases c
  · exact allocatorOverflowSentinel_worldPure
  · exact h1

theorem ite_storagePure_sentinel {fns : Array EvmFn} {ctx : Jaune.CallContext}
    {rank hidden : Nat} {c : Bool} {s1 : EvmStmt}
    (h1 : EvmStoragePure fns ctx rank hidden s1) :
    EvmStoragePure fns ctx rank hidden (if c = true then s1 else Elab.allocatorOverflowSentinel) := by
  cases c
  · exact allocatorOverflowSentinel_worldPure.toStoragePure
  · exact h1

theorem ite_tstoragePure_sentinel {fns : Array EvmFn} {ctx : Jaune.CallContext}
    {rank hidden : Nat} {c : Bool} {s1 : EvmStmt}
    (h1 : EvmTStoragePure fns ctx rank hidden s1) :
    EvmTStoragePure fns ctx rank hidden (if c = true then s1 else Elab.allocatorOverflowSentinel) := by
  cases c
  · exact allocatorOverflowSentinel_worldPure.toTStoragePure
  · exact h1

theorem ite_haltsWhen_sentinel {fns : Array EvmFn} {ctx : Jaune.CallContext}
    {rank hidden : Nat} {P : Jaune.Frame.State → Prop} {c : Bool} {s1 : EvmStmt}
    (h1 : EvmHaltsWhen fns ctx rank hidden P IsRevertOrHalt s1) :
    EvmHaltsWhen fns ctx rank hidden P IsRevertOrHalt
      (if c = true then s1 else Elab.allocatorOverflowSentinel) := by
  cases c
  · exact allocatorOverflowSentinel_halts
  · exact h1

theorem runEntrypoint_worldPure {fns : Array EvmFn} {ctx : Jaune.CallContext}
    {rank hidden : Nat} {m : Elab.EvmBuildM Unit}
    (h : EvmWorldPure fns ctx rank hidden
      (EvmDsl.seqList (m.run Elab.EvmBuildState.entrypoint).2.stmts)) :
    EvmWorldPure fns ctx rank hidden (Elab.runEntrypoint m) := by
  unfold Elab.runEntrypoint; exact ite_worldPure_sentinel h

theorem runEntrypoint_storagePure {fns : Array EvmFn} {ctx : Jaune.CallContext}
    {rank hidden : Nat} {m : Elab.EvmBuildM Unit}
    (h : EvmStoragePure fns ctx rank hidden
      (EvmDsl.seqList (m.run Elab.EvmBuildState.entrypoint).2.stmts)) :
    EvmStoragePure fns ctx rank hidden (Elab.runEntrypoint m) := by
  unfold Elab.runEntrypoint; exact ite_storagePure_sentinel h

theorem runEntrypoint_tstoragePure {fns : Array EvmFn} {ctx : Jaune.CallContext}
    {rank hidden : Nat} {m : Elab.EvmBuildM Unit}
    (h : EvmTStoragePure fns ctx rank hidden
      (EvmDsl.seqList (m.run Elab.EvmBuildState.entrypoint).2.stmts)) :
    EvmTStoragePure fns ctx rank hidden (Elab.runEntrypoint m) := by
  unfold Elab.runEntrypoint; exact ite_tstoragePure_sentinel h

theorem runEntrypoint_haltsWhen {fns : Array EvmFn} {ctx : Jaune.CallContext}
    {rank hidden : Nat} {P : Jaune.Frame.State → Prop} {m : Elab.EvmBuildM Unit}
    (h : EvmHaltsWhen fns ctx rank hidden P IsRevertOrHalt
      (EvmDsl.seqList (m.run Elab.EvmBuildState.entrypoint).2.stmts)) :
    EvmHaltsWhen fns ctx rank hidden P IsRevertOrHalt (Elab.runEntrypoint m) := by
  unfold Elab.runEntrypoint; exact ite_haltsWhen_sentinel h

theorem runSubroutine_worldPure {fns : Array EvmFn} {ctx : Jaune.CallContext}
    {rank hidden : Nat} {name : String} {m : Elab.EvmBuildM Unit}
    (h : EvmWorldPure fns ctx rank hidden
      (EvmDsl.seqList (m.run Elab.EvmBuildState.subroutine).2.stmts)) :
    EvmWorldPure fns ctx rank hidden (Elab.runSubroutine name m).body := by
  unfold Elab.runSubroutine; exact ite_worldPure_sentinel h

theorem runSubroutine_storagePure {fns : Array EvmFn} {ctx : Jaune.CallContext}
    {rank hidden : Nat} {name : String} {m : Elab.EvmBuildM Unit}
    (h : EvmStoragePure fns ctx rank hidden
      (EvmDsl.seqList (m.run Elab.EvmBuildState.subroutine).2.stmts)) :
    EvmStoragePure fns ctx rank hidden (Elab.runSubroutine name m).body := by
  unfold Elab.runSubroutine; exact ite_storagePure_sentinel h

theorem runSubroutine_tstoragePure {fns : Array EvmFn} {ctx : Jaune.CallContext}
    {rank hidden : Nat} {name : String} {m : Elab.EvmBuildM Unit}
    (h : EvmTStoragePure fns ctx rank hidden
      (EvmDsl.seqList (m.run Elab.EvmBuildState.subroutine).2.stmts)) :
    EvmTStoragePure fns ctx rank hidden (Elab.runSubroutine name m).body := by
  unfold Elab.runSubroutine; exact ite_tstoragePure_sentinel h

theorem runSubroutine_haltsWhen {fns : Array EvmFn} {ctx : Jaune.CallContext}
    {rank hidden : Nat} {P : Jaune.Frame.State → Prop} {name : String} {m : Elab.EvmBuildM Unit}
    (h : EvmHaltsWhen fns ctx rank hidden P IsRevertOrHalt
      (EvmDsl.seqList (m.run Elab.EvmBuildState.subroutine).2.stmts)) :
    EvmHaltsWhen fns ctx rank hidden P IsRevertOrHalt (Elab.runSubroutine name m).body := by
  unfold Elab.runSubroutine; exact ite_haltsWhen_sentinel h

theorem runExpr_worldPure {fns : Array EvmFn} {ctx : Jaune.CallContext}
    {rank hidden : Nat} {m : Elab.EvmExprM}
    (h : EvmWorldPure fns ctx rank hidden (m.run Elab.EvmBuildState.entrypoint).1) :
    EvmWorldPure fns ctx rank hidden (Elab.runExpr m) := by
  unfold Elab.runExpr; exact ite_worldPure_sentinel h

theorem runExpr_storagePure {fns : Array EvmFn} {ctx : Jaune.CallContext}
    {rank hidden : Nat} {m : Elab.EvmExprM}
    (h : EvmStoragePure fns ctx rank hidden (m.run Elab.EvmBuildState.entrypoint).1) :
    EvmStoragePure fns ctx rank hidden (Elab.runExpr m) := by
  unfold Elab.runExpr; exact ite_storagePure_sentinel h

theorem runExpr_tstoragePure {fns : Array EvmFn} {ctx : Jaune.CallContext}
    {rank hidden : Nat} {m : Elab.EvmExprM}
    (h : EvmTStoragePure fns ctx rank hidden (m.run Elab.EvmBuildState.entrypoint).1) :
    EvmTStoragePure fns ctx rank hidden (Elab.runExpr m) := by
  unfold Elab.runExpr; exact ite_tstoragePure_sentinel h

theorem projPure_seqList_all {α : Type} {proj : Jaune.World → α}
    {fns : Array EvmFn} {ctx : Jaune.CallContext} {rank hidden : Nat}
    {xs : List EvmStmt} (h : ∀ s ∈ xs, EvmProjPure proj fns ctx rank hidden s) :
    EvmProjPure proj fns ctx rank hidden (EvmDsl.seqList xs) := by
  induction xs with
  | nil => exact projPure_skip
  | cons x xs ih =>
    cases xs with
    | nil => exact h x (List.mem_cons_self ..)
    | cons y ys =>
      exact projPure_seq (h x (List.mem_cons_self ..))
        (ih fun s hs => h s (List.mem_cons_of_mem _ hs))

theorem all_mem_nil {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α), P x := by
  intro _ h; cases h

theorem all_mem_cons {α : Type} {P : α → Prop} {x : α} {xs : List α}
    (hx : P x) (hxs : ∀ y ∈ xs, P y) : ∀ y ∈ x :: xs, P y := by
  intro y hy
  simp only [List.mem_cons] at hy
  rcases hy with rfl | hy
  · exact hx
  · exact hxs y hy

theorem writeAsciiChunksAux_worldPure {fns : Array EvmFn} {ctx : Jaune.CallContext}
    {rank hidden : Nat} {fuel off : Nat} {bs : List UInt8} :
    ∀ s ∈ EvmDsl.writeAsciiChunksAux fuel off bs, EvmWorldPure fns ctx rank hidden s := by
  induction fuel generalizing off bs with
  | zero => intro s hs; cases hs
  | succ fuel ih =>
    unfold EvmDsl.writeAsciiChunksAux
    cases bs with
    | nil => intro s hs; cases hs
    | cons b rest =>
      intro s hs
      simp only [List.mem_cons] at hs
      rcases hs with rfl | hTail
      · unfold EvmDsl.mstore EvmDsl.seqList
        exact projPure_seq (projPure_pushWord _)
          (projPure_seq (projPure_pushNat _) (projPure_prim_world (by decide)))
      · exact ih s hTail

/-- Embedded expression purity predicate for `EvmDsl.PackedField`. -/
def PackedField.ProjPure {α : Type} (proj : Jaune.World → α)
    (fns : Array EvmFn) (ctx : Jaune.CallContext) (rank hidden : Nat) :
    EvmDsl.PackedField → Prop
  | .ascii _ => True
  | .b32 e   => EvmProjPure proj fns ctx rank hidden e
  | .b24 e   => EvmProjPure proj fns ctx rank hidden e
  | .b16 e   => EvmProjPure proj fns ctx rank hidden e
  | .addr e  => EvmProjPure proj fns ctx rank hidden e
  | .u128 e  => EvmProjPure proj fns ctx rank hidden e
  | .u64 e   => EvmProjPure proj fns ctx rank hidden e
  | .u32 e   => EvmProjPure proj fns ctx rank hidden e

private theorem eKeccakPackedAt_projPure_gen {α : Type} {proj : Jaune.World → α}
    {fns : Array EvmFn} {ctx : Jaune.CallContext} {rank hidden : Nat}
    (hLift : ∀ s, EvmWorldPure fns ctx rank hidden s → EvmProjPure proj fns ctx rank hidden s)
    (bufBase : Nat) (fields : List EvmDsl.PackedField)
    (hFields : ∀ f ∈ fields, PackedField.ProjPure proj fns ctx rank hidden f) :
    EvmProjPure proj fns ctx rank hidden (EvmDsl.eKeccakPackedAt bufBase fields) := by
  unfold EvmDsl.eKeccakPackedAt
  have hMstore : ∀ (off : Nat) (e : EvmStmt),
      EvmProjPure proj fns ctx rank hidden e →
      EvmProjPure proj fns ctx rank hidden (EvmDsl.mstore (EvmDsl.pushNat off) e) := by
    intro off e he
    unfold EvmDsl.mstore EvmDsl.seqList
    exact projPure_seq he (projPure_seq (projPure_pushNat off) (hLift _ (projPure_prim_world (by decide))))
  have hShl : ∀ (e : EvmStmt) (n : Nat),
      EvmProjPure proj fns ctx rank hidden e →
      EvmProjPure proj fns ctx rank hidden (EvmDsl.eShl e (EvmDsl.pushNat n)) := by
    intro e n he
    unfold EvmDsl.eShl EvmDsl.seqList
    exact projPure_seq he (projPure_seq (projPure_pushNat n) (hLift _ (projPure_prim_world (by decide))))
  have hFold : ∀ (fs : List EvmDsl.PackedField) (acc : List EvmStmt × Nat),
      (∀ s ∈ acc.1, EvmProjPure proj fns ctx rank hidden s) →
      (∀ f ∈ fs, PackedField.ProjPure proj fns ctx rank hidden f) →
      ∀ s ∈ (fs.foldl (fun (acc : List EvmStmt × Nat) (f : EvmDsl.PackedField) =>
        let (revStmts, curOff) := acc
        match f with
        | .ascii tag =>
          let bs := asciiBytes tag
          let chunks := EvmDsl.writeAsciiChunksAux bs.length (bufBase + curOff) bs
          (chunks.reverse ++ revStmts, curOff + bs.length)
        | .b32 e  => (EvmDsl.mstore (EvmDsl.pushNat (bufBase + curOff)) e :: revStmts, curOff + 32)
        | .b24 e  => (EvmDsl.mstore (EvmDsl.pushNat (bufBase + curOff)) e :: revStmts, curOff + 24)
        | .b16 e  => (EvmDsl.mstore (EvmDsl.pushNat (bufBase + curOff)) e :: revStmts, curOff + 16)
        | .addr e => (EvmDsl.mstore (EvmDsl.pushNat (bufBase + curOff)) (EvmDsl.eShl e (EvmDsl.pushNat 96)) :: revStmts, curOff + 20)
        | .u128 e => (EvmDsl.mstore (EvmDsl.pushNat (bufBase + curOff)) (EvmDsl.eShl e (EvmDsl.pushNat 128)) :: revStmts, curOff + 16)
        | .u64 e  => (EvmDsl.mstore (EvmDsl.pushNat (bufBase + curOff)) (EvmDsl.eShl e (EvmDsl.pushNat 192)) :: revStmts, curOff + 8)
        | .u32 e  => (EvmDsl.mstore (EvmDsl.pushNat (bufBase + curOff)) (EvmDsl.eShl e (EvmDsl.pushNat 224)) :: revStmts, curOff + 4))
        acc).1, EvmProjPure proj fns ctx rank hidden s := by
    intro fs
    induction fs with
    | nil => intro acc hAcc _; exact hAcc
    | cons f fs ih =>
      intro acc hAcc hFs
      rcases acc with ⟨revStmts, curOff⟩
      have hf := hFs f (List.mem_cons_self ..)
      have hTail := fun x hx => hFs x (List.mem_cons_of_mem _ hx)
      cases f with
      | ascii tag =>
        apply ih _ _ hTail
        intro s hs
        rw [List.mem_append, List.mem_reverse] at hs
        rcases hs with hs | hs
        · exact hLift s (writeAsciiChunksAux_worldPure s hs)
        · exact hAcc s hs
      | b32 e => exact ih _ (all_mem_cons (hMstore _ e hf) hAcc) hTail
      | b24 e => exact ih _ (all_mem_cons (hMstore _ e hf) hAcc) hTail
      | b16 e => exact ih _ (all_mem_cons (hMstore _ e hf) hAcc) hTail
      | addr e => exact ih _ (all_mem_cons (hMstore _ _ (hShl e 96 hf)) hAcc) hTail
      | u128 e => exact ih _ (all_mem_cons (hMstore _ _ (hShl e 128 hf)) hAcc) hTail
      | u64 e => exact ih _ (all_mem_cons (hMstore _ _ (hShl e 192 hf)) hAcc) hTail
      | u32 e => exact ih _ (all_mem_cons (hMstore _ _ (hShl e 224 hf)) hAcc) hTail
  have hWrites := hFold fields ([], 0) all_mem_nil hFields
  apply projPure_seqList_all
  intro s hs
  rw [List.mem_append, List.mem_reverse, List.mem_singleton] at hs
  rcases hs with hs | rfl
  · exact hWrites s hs
  · unfold EvmDsl.eKeccakMem EvmDsl.seqList
    exact projPure_seq (projPure_pushNat _)
      (projPure_seq (projPure_pushNat _) (hLift _ (projPure_prim_world (by decide))))

theorem eKeccakPackedAt_worldPure {fns : Array EvmFn} {ctx : Jaune.CallContext}
    {rank hidden : Nat} {bufBase : Nat} {fields : List EvmDsl.PackedField}
    (hFields : ∀ f ∈ fields, PackedField.ProjPure id fns ctx rank hidden f) :
    EvmWorldPure fns ctx rank hidden (EvmDsl.eKeccakPackedAt bufBase fields) :=
  eKeccakPackedAt_projPure_gen (fun _ h => h) bufBase fields hFields

theorem eKeccakPackedAt_storagePure {fns : Array EvmFn} {ctx : Jaune.CallContext}
    {rank hidden : Nat} {bufBase : Nat} {fields : List EvmDsl.PackedField}
    (hFields : ∀ f ∈ fields, PackedField.ProjPure Jaune.World.state fns ctx rank hidden f) :
    EvmStoragePure fns ctx rank hidden (EvmDsl.eKeccakPackedAt bufBase fields) :=
  eKeccakPackedAt_projPure_gen (fun _ h => h.toStoragePure) bufBase fields hFields

theorem eKeccakPackedAt_tstoragePure {fns : Array EvmFn} {ctx : Jaune.CallContext}
    {rank hidden : Nat} {bufBase : Nat} {fields : List EvmDsl.PackedField}
    (hFields : ∀ f ∈ fields, PackedField.ProjPure Jaune.World.transientStorage fns ctx rank hidden f) :
    EvmTStoragePure fns ctx rank hidden (EvmDsl.eKeccakPackedAt bufBase fields) :=
  eKeccakPackedAt_projPure_gen (fun _ h => h.toTStoragePure) bufBase fields hFields

theorem packedFields_nil {α : Type} {proj : Jaune.World → α}
    {fns : Array EvmFn} {ctx : Jaune.CallContext} {rank hidden : Nat} :
    ∀ f ∈ ([] : List EvmDsl.PackedField), PackedField.ProjPure proj fns ctx rank hidden f :=
  all_mem_nil

theorem packedFields_cons_ascii {α : Type} {proj : Jaune.World → α}
    {fns : Array EvmFn} {ctx : Jaune.CallContext} {rank hidden : Nat}
    {tag : String} {fs : List EvmDsl.PackedField}
    (hfs : ∀ f ∈ fs, PackedField.ProjPure proj fns ctx rank hidden f) :
    ∀ f ∈ (EvmDsl.PackedField.ascii tag :: fs), PackedField.ProjPure proj fns ctx rank hidden f :=
  all_mem_cons trivial hfs

theorem packedFields_cons_b32 {α : Type} {proj : Jaune.World → α}
    {fns : Array EvmFn} {ctx : Jaune.CallContext} {rank hidden : Nat}
    {e : EvmStmt} {fs : List EvmDsl.PackedField}
    (he : EvmProjPure proj fns ctx rank hidden e)
    (hfs : ∀ f ∈ fs, PackedField.ProjPure proj fns ctx rank hidden f) :
    ∀ f ∈ (EvmDsl.PackedField.b32 e :: fs), PackedField.ProjPure proj fns ctx rank hidden f :=
  all_mem_cons he hfs

theorem packedFields_cons_b24 {α : Type} {proj : Jaune.World → α}
    {fns : Array EvmFn} {ctx : Jaune.CallContext} {rank hidden : Nat}
    {e : EvmStmt} {fs : List EvmDsl.PackedField}
    (he : EvmProjPure proj fns ctx rank hidden e)
    (hfs : ∀ f ∈ fs, PackedField.ProjPure proj fns ctx rank hidden f) :
    ∀ f ∈ (EvmDsl.PackedField.b24 e :: fs), PackedField.ProjPure proj fns ctx rank hidden f :=
  all_mem_cons he hfs

theorem packedFields_cons_b16 {α : Type} {proj : Jaune.World → α}
    {fns : Array EvmFn} {ctx : Jaune.CallContext} {rank hidden : Nat}
    {e : EvmStmt} {fs : List EvmDsl.PackedField}
    (he : EvmProjPure proj fns ctx rank hidden e)
    (hfs : ∀ f ∈ fs, PackedField.ProjPure proj fns ctx rank hidden f) :
    ∀ f ∈ (EvmDsl.PackedField.b16 e :: fs), PackedField.ProjPure proj fns ctx rank hidden f :=
  all_mem_cons he hfs

theorem packedFields_cons_addr {α : Type} {proj : Jaune.World → α}
    {fns : Array EvmFn} {ctx : Jaune.CallContext} {rank hidden : Nat}
    {e : EvmStmt} {fs : List EvmDsl.PackedField}
    (he : EvmProjPure proj fns ctx rank hidden e)
    (hfs : ∀ f ∈ fs, PackedField.ProjPure proj fns ctx rank hidden f) :
    ∀ f ∈ (EvmDsl.PackedField.addr e :: fs), PackedField.ProjPure proj fns ctx rank hidden f :=
  all_mem_cons he hfs

theorem packedFields_cons_u128 {α : Type} {proj : Jaune.World → α}
    {fns : Array EvmFn} {ctx : Jaune.CallContext} {rank hidden : Nat}
    {e : EvmStmt} {fs : List EvmDsl.PackedField}
    (he : EvmProjPure proj fns ctx rank hidden e)
    (hfs : ∀ f ∈ fs, PackedField.ProjPure proj fns ctx rank hidden f) :
    ∀ f ∈ (EvmDsl.PackedField.u128 e :: fs), PackedField.ProjPure proj fns ctx rank hidden f :=
  all_mem_cons he hfs

theorem packedFields_cons_u64 {α : Type} {proj : Jaune.World → α}
    {fns : Array EvmFn} {ctx : Jaune.CallContext} {rank hidden : Nat}
    {e : EvmStmt} {fs : List EvmDsl.PackedField}
    (he : EvmProjPure proj fns ctx rank hidden e)
    (hfs : ∀ f ∈ fs, PackedField.ProjPure proj fns ctx rank hidden f) :
    ∀ f ∈ (EvmDsl.PackedField.u64 e :: fs), PackedField.ProjPure proj fns ctx rank hidden f :=
  all_mem_cons he hfs

theorem packedFields_cons_u32 {α : Type} {proj : Jaune.World → α}
    {fns : Array EvmFn} {ctx : Jaune.CallContext} {rank hidden : Nat}
    {e : EvmStmt} {fs : List EvmDsl.PackedField}
    (he : EvmProjPure proj fns ctx rank hidden e)
    (hfs : ∀ f ∈ fs, PackedField.ProjPure proj fns ctx rank hidden f) :
    ∀ f ∈ (EvmDsl.PackedField.u32 e :: fs), PackedField.ProjPure proj fns ctx rank hidden f :=
  all_mem_cons he hfs

/-! ## 4. Lean 4 Proof Tactics (`evm_step`, `evm_vcgen`, `evm_frame`) -/

/-- Helper syntax: normalize `Elab` monad builders (`evm_block` / `evm_fn` / `evm_expr`) down to
    their underlying `EvmStmt` structure WITHOUT ever reducing `pushWord`, `abiSelectorLeftWord`,
    or `keccak256Word` (keeping tactic execution instant even on 20 KB contracts). -/
macro "evm_unfold_elab" : tactic =>
  `(tactic| (
    try simp only [
      Elab.EvmBuildState.entrypoint, Elab.EvmBuildState.subroutine,
      Elab.emitM, Elab.allocVarM, Elab.letVarM, Elab.assignVarM,
      Elab.letAbiUintM, Elab.letAbiFixedBytesM, Elab.buildSubBlockM,
      Elab.requireM, Elab.requireRevert2M, Elab.revertM, Elab.revert2M,
      Elab.sstoreM, Elab.sstoreMapM, Elab.tstoreM, Elab.tstoreMapM, Elab.mstoreM,
      Elab.whenM, Elab.ifElseM, Elab.whileM, Elab.withTMutexM,
      Elab.emitEventM, Elab.returnWordsM, Elab.stopM, Elab.callSubM, Elab.callSubRetM,
      Elab.eSloadM, Elab.eSloadMapM, Elab.eTloadM, Elab.eTloadMapM, Elab.eMloadM, Elab.eCdM,
      Elab.keccakPackM, Elab.elabPackedFieldsM, Elab.PackedFieldM.elab,
      Elab.packedFieldsMByteLen, Elab.PackedFieldM.byteLen, Elab.keccakFrameSize,
      Elab.scratchArenaBase,
      modify, modifyGet, MonadStateOf.modifyGet, get, MonadState.get, getThe,
      MonadStateOf.get, set, MonadStateOf.set, bind, Bind.bind, pure, Pure.pure,
      StateT.run, StateT.bind, StateT.pure, StateT.get, StateT.set, StateT.modifyGet,
      List.cons_append, List.nil_append, List.foldl, List.map,
      List.mapM, List.mapM.loop, List.reverse, List.reverseAux, List.zipIdx,
      ForIn.forIn, forIn, Nat.max, id,
      EvmDsl.seqList
    ]
  ))

/-- Helper syntax: normalize pure `EvmDsl` combinators down to core `EvmStmt` constructors while
    keeping `pushWord` / `pushNat` / `pushU32` / `eKeccakPackedAt` opaque (so `keccak256Word` and
    `asciiBytes` are never reduced). -/
macro "evm_unfold_dsl" : tactic =>
  `(tactic| (
    try simp only [
      EvmDsl.seqList, EvmDsl.ifThenElse, EvmDsl.whenDo, EvmDsl.unlessDo, EvmDsl.whileDo,
      EvmDsl.require, EvmDsl.revertErr, EvmDsl.revertErr2, EvmDsl.requireCalldataMin,
      EvmDsl.stopOk, EvmDsl.returnWords, EvmDsl.emitEvent,
      EvmDsl.mstore, EvmDsl.mstore8, EvmDsl.setVar, EvmDsl.getVar,
      EvmDsl.sstore, EvmDsl.sstoreMap, EvmDsl.tstore, EvmDsl.tstoreMap,
      EvmDsl.eSload, EvmDsl.eSloadMap, EvmDsl.eTload, EvmDsl.eTloadMap,
      EvmDsl.eMapSlot, EvmDsl.eMapSlot2, EvmDsl.eMload, EvmDsl.eKeccakMem,
      EvmDsl.eKeccakPacked,
      EvmDsl.PackedField.byteLen, EvmDsl.eCalldataLoad, EvmDsl.eCallSelector,
      EvmDsl.eCallvalue, EvmDsl.eCaller, EvmDsl.eCalldataSize, EvmDsl.eAddress,
      EvmDsl.eChainId, EvmDsl.eTimestamp, EvmDsl.eSelfBalance, EvmDsl.eGas,
      EvmDsl.eReturndataSize, EvmDsl.calldataCopy, EvmDsl.returndataCopy,
      EvmDsl.eIsZero, EvmDsl.eEq, EvmDsl.eNe, EvmDsl.eLt, EvmDsl.eGt,
      EvmDsl.eLe, EvmDsl.eGe, EvmDsl.eAdd, EvmDsl.eSub, EvmDsl.eMul, EvmDsl.eDiv,
      EvmDsl.eMod, EvmDsl.eAnd, EvmDsl.eOr, EvmDsl.eXor, EvmDsl.eShl, EvmDsl.eShr,
      EvmDsl.binOp, EvmDsl.unOp,
      EvmDsl.decodeAbiUintToVar, EvmDsl.decodeAbiFixedBytesToVar,
      List.cons_append, List.nil_append, List.map, List.reverse,
      List.reverseAux, List.zipIdx, List.foldl, List.length
    ]
  ))

/-- `evm_step`: apply one structural Hoare, termination-guard, or frame-preservation rule to the
    current goal (unfolding `Elab` / `EvmDsl` combinators while keeping `pushWord` opaque). -/
macro "evm_step" : tactic =>
  `(tactic| (
    try with_reducible apply runEntrypoint_haltsWhen
    try with_reducible apply runSubroutine_haltsWhen
    try with_reducible apply runEntrypoint_worldPure
    try with_reducible apply runEntrypoint_storagePure
    try with_reducible apply runEntrypoint_tstoragePure
    try with_reducible apply runSubroutine_worldPure
    try with_reducible apply runSubroutine_storagePure
    try with_reducible apply runSubroutine_tstoragePure
    try with_reducible apply runExpr_worldPure
    try with_reducible apply runExpr_storagePure
    try with_reducible apply runExpr_tstoragePure
    evm_unfold_elab
    first
      | exact hoare_skip (fun _ h => h)
      | with_reducible apply requireNonPayable_halts_on_value
      | with_reducible apply requireTMutexZero_halts_when_locked
      | with_reducible apply revertErr_halts
      | with_reducible apply haltsWhen_seq_left
      | with_reducible apply hoare_seq
      | with_reducible apply hoare_ifNz
      | with_reducible apply hoare_halt
      | with_reducible apply eKeccakPackedAt_worldPure
      | with_reducible apply eKeccakPackedAt_storagePure
      | with_reducible apply eKeccakPackedAt_tstoragePure
      | with_reducible apply projPure_skip
      | with_reducible apply projPure_halt
      | with_reducible apply projPure_pushWord
      | with_reducible apply projPure_pushNat
      | with_reducible apply projPure_pushU32
      | with_reducible apply projPure_seq
      | with_reducible apply projPure_ifNz
      | with_reducible apply projPure_whileNz
      | with_reducible apply projPure_callFn
      | (with_reducible apply projPure_prim_world; decide)
      | (with_reducible apply prim_storagePure; decide)
      | (with_reducible apply prim_tstoragePure; decide)
  ))

-- Fix the intermediate predicate when replaying a preserving prefix.
-- For a changing prefix use hoare_seq with an explicit intermediate assertion.
private theorem hoare_seq_preserving {fns ctx rank hidden P Q R s1 s2}
    (h1 : EvmHoare fns ctx rank hidden P P R s1)
    (h2 : EvmHoare fns ctx rank hidden P Q R s2) :
    EvmHoare fns ctx rank hidden P Q R (.seq s1 s2) :=
  hoare_seq h1 h2

/-- Decompose guard prefixes and preserving sequences, leaving any nontrivial
    conditional VC (including glue failure cases) for the caller. -/
macro "evm_vcgen" : tactic =>
  `(tactic| (
    try with_reducible apply runEntrypoint_haltsWhen
    try with_reducible apply runSubroutine_haltsWhen
    evm_unfold_elab
    repeat (first
      | assumption
      | (with_reducible apply hoare_skip; intro _ h; exact h)
      | (with_reducible apply revertErr_halts)
      | (with_reducible apply requireNonPayable_halts_on_value; assumption)
      | (with_reducible apply requireTMutexZero_halts_when_locked <;> first | assumption | omega | decide)
      | (with_reducible apply haltsWhen_seq_left)
      | (with_reducible apply hoare_seq_preserving)
      | (with_reducible apply hoare_ifNz)
      | (with_reducible apply hoare_halt; intro _ _; trivial))
  ))

example (fns : Array EvmFn) (ctx : Jaune.CallContext) (rank hidden : Nat)
    (P : Jaune.Frame.State → Prop) (R : Except Jaune.Fault Jaune.Frame.Exit → Prop) :
    EvmHoare fns ctx rank hidden P P R (.seq .skip .skip) := by
  evm_vcgen

example (fns : Array EvmFn) (ctx : Jaune.CallContext) (rank hidden : Nat) :
    EvmHoare fns ctx rank hidden (fun _ => True) (fun _ => True) (fun _ => True)
      (.seq .skip (.ifNz .skip .skip)) := by
  evm_vcgen
  intro s _
  repeat' first | trivial | split

section LoopAndCallExamples
variable (fns : Array EvmFn) (ctx : Jaune.CallContext) (rank hidden : Nat) (mem : Jaune.Memory)
  (w : Jaune.World)

-- `while (x != 0) x := x - 1`: DUP1 is the condition, and PUSH1 1, SWAP1, SUB the body.
private def countdown : EvmStmt :=
  .whileNz (.prim (.coreOp 0x80))
    (.seq (.prim (.pushBytes [1])) (.seq (.prim (.coreOp 0x90)) (.prim (.coreOp 0x03))))

-- Stores 7 at 0: PUSH1 7, PUSH0, MSTORE.
private def store7 : EvmFn :=
  ⟨"store7", .seq (.prim (.pushBytes [7])) (.seq (.prim (.coreOp 0x5f)) (.prim (.coreOp 0x52)))⟩

-- The stack and the first word of memory after `stmt`, from the stack `st` and empty memory, with `store7`
-- at index 0; `none` if it halts.
private def runFrom (st : List Jaune.U256) (stmt : EvmStmt) : Option (List Jaune.U256 × Nat) :=
  let s : Jaune.Frame.State :=
    { machine := { stack := st, memory := .empty, gasLeft := 1000, returnData := [],
                   stateGas := { left := 0, baseline := 0, spilled := 0, committedSpill := 0 } }
      world := { state := .empty, transientStorage := .empty }
      substate := { logs := [], refund := 0, selfDestructs := .emptyWithCapacity,
                    accessedAddresses := .emptyWithCapacity, accessedStorageKeys := .emptyWithCapacity,
                    touchedAccounts := .emptyWithCapacity }
      trail := { createdAccounts := .emptyWithCapacity } }
  match evalStmt #[store7] default 1 stmt 0 s with
  | .cont s' => some (s'.machine.stack, bytesToNatBE (s'.machine.memory.data.toList.take 32))
  | .halt _ => none

-- The triples below say what holds if the code falls through. These runs do fall through.
#guard runFrom [2] countdown == some ([0], 0)
#guard runFrom [5, 6] (.callFn 0) == some ([5, 6], 7)

-- If the countdown falls through, exactly 0 is on the stack. It can halt only exceptionally.
example (x : Jaune.U256) : EvmHoare fns ctx rank hidden
    (OnStackMemWorld fun st m v => st = [x] ∧ m = mem ∧ v = w)
    (OnStackMemWorld fun st m v => st = [0] ∧ m = mem ∧ v = w)
    IsExceptionalHalt countdown := by
  have hR : ∀ r s, IsExceptionalHalt (.ok (.halted r s)) := fun _ _ => trivial
  refine hoare_weaken (P := OnStackMemWorld fun st m v => ∃ y, st = [y] ∧ m = mem ∧ v = w)
    (fun s h => ⟨x, h⟩) (fun _ h => h) (fun _ h => h)
    (hoare_whileNz_on (B := fun st m v => ∃ y, st = [y] ∧ m = mem ∧ v = w) hR ?_ ?_)
  · refine hoare_machine_on hR rfl (runNextOpJaune_shuffle rfl) fun st m m' v h hs hm => ?_
    obtain ⟨y, rfl, h⟩ := h
    obtain ⟨-, -, _, _, h1, h2, -, rfl⟩ := Jaune.ShuffleRow.step_ok hm
    cases h1; rw [hs] at h2; cases h2
    exact ⟨[y, y], rfl, y, [y], rfl, fun _ => ⟨y, rfl, h⟩, by rintro rfl; exact ⟨rfl, h⟩⟩
  · refine hoare_seq (M := OnStackMemWorld fun st m v => ∃ y, st = [1, y] ∧ m = mem ∧ v = w) ?_
      (hoare_seq (M := OnStackMemWorld fun st m v => ∃ y, st = [y, 1] ∧ m = mem ∧ v = w) ?_ ?_)
    · exact hoare_push_on hR rfl fun _ _ _ ⟨y, h1, h⟩ => ⟨y, h1 ▸ rfl, h⟩
    · refine hoare_machine_on hR rfl (runNextOpJaune_shuffle rfl) fun st m m' v h hs hm => ?_
      obtain ⟨y, rfl, h⟩ := h
      obtain ⟨-, -, _, _, h1, h2, -, rfl⟩ := Jaune.ShuffleRow.step_ok hm
      cases h1; rw [hs] at h2; cases h2
      exact ⟨[y, 1], rfl, y, rfl, h⟩
    · refine hoare_machine_on hR rfl (runNextOpJaune_word rfl) fun st m m' v h hs hm => ?_
      obtain ⟨y, rfl, h⟩ := h
      obtain ⟨-, ⟨a, b⟩, r, h1, -, h2, h3, -⟩ := Jaune.WordRow.step_ok hm
      rw [hs] at h1; injection h1 with e1 h1; injection h1 with e2 h1; subst e1 e2 h1
      exact ⟨[y - 1], h2, y - 1, rfl, h3 ▸ h⟩

-- If a call of `store7` falls through, the caller finds the word in memory and its own stack as it was.
example (idx : Nat) (st0 : List Jaune.U256) (hRank : idx < rank) (hFn : fns[idx]? = some store7) :
    EvmHoare fns ctx rank hidden (OnStackMemWorld fun st m v => st = st0 ∧ m = mem ∧ v = w)
      (OnStackMemWorld fun st m v => st = st0 ∧ m = mem.write 0 (Jaune.U256.toBytes 7) ∧ v = w)
      IsExceptionalHalt (.callFn idx) := by
  have hR : ∀ r s, IsExceptionalHalt (.ok (.halted r s)) := fun _ _ => trivial
  refine hoare_callFn_on hR hRank hFn fun s hs => ?_
  obtain ⟨h1, h2, h3⟩ := hs
  rw [h1, h2, h3]
  refine hoare_seq (M := OnStackMemWorld fun st m v => st = [7] ∧ m = mem ∧ v = w) ?_
    (hoare_seq (M := OnStackMemWorld fun st m v => st = [0, 7] ∧ m = mem ∧ v = w) ?_ ?_)
  · exact hoare_push_on hR rfl fun _ _ _ ⟨h1, h⟩ => ⟨h1 ▸ rfl, h⟩
  · exact hoare_push_on hR rfl fun _ _ _ ⟨h1, h⟩ => ⟨h1 ▸ rfl, h⟩
  · refine hoare_machine_on hR rfl (runNextOpJaune_memory rfl) fun st m m' v h hs hm => ?_
    obtain ⟨rfl, rfl, rfl⟩ := h
    obtain ⟨-, ⟨a, b⟩, r, pushed, h1, -, h2, h3, -⟩ := Jaune.MemoryRow.step_ok hm
    rw [hs] at h1; injection h1 with e1 h1; injection h1 with e2 h1; subst e1 e2 h1
    obtain ⟨hw, rfl⟩ := Prod.mk.inj (Option.some.inj h2)
    exact ⟨[], h3, rfl, hw.symm, rfl⟩
end LoopAndCallExamples

/-- `evm_frame`: automatically discharge `EvmWorldPure`, `EvmStoragePure`, `EvmTStoragePure`,
    `EvmProjPure`, or lifted `Jaune.Frame.run` world-preservation goals over arbitrarily nested
    structured EVM contracts (symbolically skipping `pushWord`/`keccak256Word` evaluation!). -/
macro "evm_frame" : tactic =>
  `(tactic| (
    first
      | (with_reducible apply jaune_run_worldPure; assumption; decide; assumption; assumption)
      | (try with_reducible apply runEntrypoint_worldPure
         try with_reducible apply runEntrypoint_storagePure
         try with_reducible apply runEntrypoint_tstoragePure
         try with_reducible apply runSubroutine_worldPure
         try with_reducible apply runSubroutine_storagePure
         try with_reducible apply runSubroutine_tstoragePure
         try with_reducible apply runExpr_worldPure
         try with_reducible apply runExpr_storagePure
         try with_reducible apply runExpr_tstoragePure
         evm_unfold_elab
         evm_unfold_dsl
         repeat (first
           | assumption
           | with_reducible apply packedFields_nil
           | with_reducible apply packedFields_cons_ascii
           | with_reducible apply packedFields_cons_b32
           | with_reducible apply packedFields_cons_b24
           | with_reducible apply packedFields_cons_b16
           | with_reducible apply packedFields_cons_addr
           | with_reducible apply packedFields_cons_u128
           | with_reducible apply packedFields_cons_u64
           | with_reducible apply packedFields_cons_u32
           | with_reducible apply eKeccakPackedAt_worldPure
           | with_reducible apply eKeccakPackedAt_storagePure
           | with_reducible apply eKeccakPackedAt_tstoragePure
           | with_reducible apply projPure_skip
           | with_reducible apply projPure_halt
           | with_reducible apply projPure_seq
           | with_reducible apply projPure_ifNz
           | with_reducible apply projPure_whileNz
           | with_reducible apply projPure_pushWord
           | with_reducible apply projPure_pushNat
           | with_reducible apply projPure_pushU32
           | (with_reducible apply projPure_prim_world; decide)
           | (with_reducible apply prim_storagePure; decide)
           | (with_reducible apply prim_tstoragePure; decide)))
      | (apply stmtWorldPure_sound; decide)
      | (apply stmtStoragePure_sound; decide)
      | (apply stmtTStoragePure_sound; decide)
  ))

end Dreggference.Evm.Tactics
