-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.CompileSoundSuffix

/-!
# Single steps of `Jaune.Frame.run`, and where subroutines sit

One lemma per instruction the compiler emits, stated on `Jaune.Frame.run` through
`Jaune.Frame.run_iff`, so no fuel appears; and `FnsAt`, the layout of the compiled subroutines.
-/

namespace Dreggference.Evm

set_option autoImplicit false

/-! ## 1. Fuel-Free Single-Step Reductions on `Jaune.Frame.run` -/

theorem jaune_run_step_error {r : Jaune.Frame.Running} {f : Jaune.Fault}
    (h : Jaune.step r = .error f) : Jaune.Frame.run r = .error f :=
  (Jaune.Frame.run_iff r (.error f)).mp ⟨.halt h⟩

theorem jaune_run_step_exit {r : Jaune.Frame.Running} {e : Jaune.Frame.Exit}
    (h : Jaune.step r = .ok (.exit e)) : Jaune.Frame.run r = .ok e :=
  (Jaune.Frame.run_iff r (.ok e)).mp ⟨.halt h⟩

theorem jaune_run_step_next {r : Jaune.Frame.Running} {pc' : Nat} {s' : Jaune.Frame.State}
    (h : Jaune.step r = .ok (.next pc' s')) :
    Jaune.Frame.run r = Jaune.Frame.run ⟨pc', r.context, s'⟩ :=
  (Jaune.Frame.run_iff r _).mp ⟨.next h (Jaune.Frame.Run.canonical ⟨pc', r.context, s'⟩)⟩

theorem jaune_run_step_spawn_done_err {r : Jaune.Frame.Running} {child : Jaune.Frame}
    {pending : Jaune.Pending} {pc' : Nat} {res : Except Jaune.Fault Jaune.Frame.Result}
    {out : Except Jaune.Fault Jaune.Frame.Exit}
    (hs : Jaune.step r = .ok (.spawn child pending pc'))
    (he : Jaune.enter child = .done res)
    (hr : Jaune.resumeCaller r.context.block.rules child pending res = .error out) :
    Jaune.Frame.run r = out :=
  (Jaune.Frame.run_iff r out).mp ⟨.callDoneEnd hs he hr⟩

theorem jaune_run_step_spawn_done_ok {r : Jaune.Frame.Running} {child : Jaune.Frame}
    {pending : Jaune.Pending} {pc' : Nat} {res : Except Jaune.Fault Jaune.Frame.Result}
    {s' : Jaune.Frame.State}
    (hs : Jaune.step r = .ok (.spawn child pending pc'))
    (he : Jaune.enter child = .done res)
    (hr : Jaune.resumeCaller r.context.block.rules child pending res = .ok s') :
    Jaune.Frame.run r = Jaune.Frame.run ⟨pc', r.context, s'⟩ :=
  (Jaune.Frame.run_iff r _).mp ⟨.callDone hs he hr (Jaune.Frame.Run.canonical ⟨pc', r.context, s'⟩)⟩

theorem jaune_run_step_spawn_run_err {r : Jaune.Frame.Running} {child : Jaune.Frame}
    {pending : Jaune.Pending} {pc' : Nat} {cr : Jaune.Frame.Running}
    {out : Except Jaune.Fault Jaune.Frame.Exit}
    (hs : Jaune.step r = .ok (.spawn child pending pc'))
    (he : Jaune.enter child = .run cr)
    (hr : Jaune.resumeCaller r.context.block.rules child pending
            (Jaune.Frame.run cr >>= Jaune.settle child) = .error out) :
    Jaune.Frame.run r = out :=
  (Jaune.Frame.run_iff r out).mp ⟨.callRanEnd hs he (Jaune.Frame.Run.canonical cr) hr⟩

theorem jaune_run_step_spawn_run_ok {r : Jaune.Frame.Running} {child : Jaune.Frame}
    {pending : Jaune.Pending} {pc' : Nat} {cr : Jaune.Frame.Running}
    {s' : Jaune.Frame.State}
    (hs : Jaune.step r = .ok (.spawn child pending pc'))
    (he : Jaune.enter child = .run cr)
    (hr : Jaune.resumeCaller r.context.block.rules child pending
            (Jaune.Frame.run cr >>= Jaune.settle child) = .ok s') :
    Jaune.Frame.run r = Jaune.Frame.run ⟨pc', r.context, s'⟩ :=
  (Jaune.Frame.run_iff r _).mp
    ⟨.callRan hs he (Jaune.Frame.Run.canonical cr) hr (Jaune.Frame.Run.canonical ⟨pc', r.context, s'⟩)⟩

/-- A finite execution prefix of one frame. A call steps over a child only by
entering it, running it when necessary, settling and resuming the suspended caller.
Thus the endpoint can serve as a witness to a read in the compiled execution. -/
inductive RunPrefix : Jaune.Frame.Running → Jaune.Frame.Running → Prop where
  | refl {r} : RunPrefix r r
  | trans {r t u} : RunPrefix r t → RunPrefix t u → RunPrefix r u
  | next {r pc s} (step : Jaune.step r = .ok (.next pc s)) :
      RunPrefix r ⟨pc, r.context, s⟩
  | callDone {r child pending pc res s}
      (step : Jaune.step r = .ok (.spawn child pending pc))
      (enter : Jaune.enter child = .done res)
      (resume : Jaune.resumeCaller r.context.block.rules child pending res = .ok s) :
      RunPrefix r ⟨pc, r.context, s⟩
  | callRan {r child pending pc cr s}
      (step : Jaune.step r = .ok (.spawn child pending pc))
      (enter : Jaune.enter child = .run cr)
      (resume : Jaune.resumeCaller r.context.block.rules child pending
        (Jaune.Frame.run cr >>= Jaune.settle child) = .ok s) :
      RunPrefix r ⟨pc, r.context, s⟩

theorem RunPrefix.run_eq {r t} (h : RunPrefix r t) : Jaune.Frame.run r = Jaune.Frame.run t := by
  induction h with
  | refl => rfl
  | trans _ _ h₁ h₂ => exact h₁.trans h₂
  | next h => exact jaune_run_step_next h
  | callDone hs he hr => exact jaune_run_step_spawn_done_ok hs he hr
  | callRan hs he hr => exact jaune_run_step_spawn_run_ok hs he hr

/-- Exact reduction of `Jaune.Frame.run` at any `Jaune.NextOp` (plain, push, or multi-frame call). -/
theorem jaune_run_at_nextOp {ctx : Jaune.CallContext} {pc : Nat} {s : Jaune.Frame.State}
    {n : Jaune.NextOp} (hOp : Jaune.ByteArray.getOp ctx.code pc = some (.next n)) :
    match runNextOpAt pc ctx s n with
    | .halt out => Jaune.Frame.run ⟨pc, ctx, s⟩ = out
    | .cont s' => RunPrefix ⟨pc, ctx, s⟩ ⟨pc + n.size, ctx, s'⟩ := by
  have hStepEq : Jaune.step ⟨pc, ctx, s⟩ = .ok (Jaune.NextOp.step ⟨pc, ctx, s⟩ n) := by
    unfold Jaune.step Jaune.Frame.Running.getOp
    simp only [hOp]
  unfold runNextOpAt
  cases hN : Jaune.NextOp.step ⟨pc, ctx, s⟩ n with
  | exit e =>
    rw [hN] at hStepEq
    exact jaune_run_step_exit hStepEq
  | next pc' s' =>
    have hPcEq : pc' = pc + n.size := by
      unfold Jaune.NextOp.step at hN
      cases n <;> simp only [Jaune.Step.ofHalt, Jaune.MessageOp.Outcome.toStep] at hN
      all_goals repeat' split at hN
      all_goals try cases hN
      all_goals rfl
    subst hPcEq
    rw [hN] at hStepEq
    exact RunPrefix.next hStepEq
  | spawn child pending pc' =>
    have hPcEq : pc' = pc + n.size := by
      unfold Jaune.NextOp.step at hN
      cases n <;> simp only [Jaune.Step.ofHalt, Jaune.MessageOp.Outcome.toStep] at hN
      all_goals repeat' split at hN
      all_goals try cases hN
      all_goals rfl
    subst hPcEq
    rw [hN] at hStepEq
    cases hEnt : Jaune.enter child with
    | done res =>
      dsimp only
      rw [hEnt]; dsimp only
      cases hr : Jaune.resumeCaller ctx.block.rules child pending res with
      | error out => dsimp only; exact jaune_run_step_spawn_done_err hStepEq hEnt hr
      | ok s' => dsimp only; exact RunPrefix.callDone hStepEq hEnt hr
    | run cr =>
      dsimp only
      rw [hEnt]; dsimp only
      cases hr : Jaune.resumeCaller ctx.block.rules child pending (Jaune.Frame.run cr >>= Jaune.settle child) with
      | error out => dsimp only; exact jaune_run_step_spawn_run_err hStepEq hEnt hr
      | ok s' => dsimp only; exact RunPrefix.callRan hStepEq hEnt hr

/-- Exact reduction of `Jaune.Frame.run` at any terminal `HaltOp` (`STOP`, `RETURN`, `REVERT`, `INVALID`). -/
theorem jaune_run_at_haltOp {ctx : Jaune.CallContext} {pc : Nat} {s : Jaune.Frame.State}
    {hop : HaltOp} {rest : List UInt8} (hAt : CodeAt ctx.code pc (encodeHaltOp hop ++ rest)) :
    Jaune.Frame.run ⟨pc, ctx, s⟩ = evalHaltOpRaw hop ctx s := by
  cases hop with
  | stop =>
    have hStep : Jaune.step ⟨pc, ctx, s⟩ = (Jaune.HaltOp.step ctx s .stop).map .exit := by
      unfold Jaune.step Jaune.Frame.Running.getOp; rw [hAt.getOp_stop]
    exact jaune_run_step_exit hStep
  | returnOp =>
    have hStep : Jaune.step ⟨pc, ctx, s⟩ = (Jaune.HaltOp.step ctx s .return_).map .exit := by
      unfold Jaune.step Jaune.Frame.Running.getOp; rw [hAt.getOp_return]
    unfold evalHaltOpRaw
    cases hH : Jaune.HaltOp.step ctx s .return_ with
    | error f => rw [hH] at hStep; exact jaune_run_step_error hStep
    | ok e => rw [hH] at hStep; exact jaune_run_step_exit hStep
  | revertOp =>
    have hStep : Jaune.step ⟨pc, ctx, s⟩ = (Jaune.HaltOp.step ctx s .revert).map .exit := by
      unfold Jaune.step Jaune.Frame.Running.getOp; rw [hAt.getOp_revert]
    unfold evalHaltOpRaw
    cases hH : Jaune.HaltOp.step ctx s .revert with
    | error f => rw [hH] at hStep; exact jaune_run_step_error hStep
    | ok e => rw [hH] at hStep; exact jaune_run_step_exit hStep
  | invalid =>
    have hStep : Jaune.step ⟨pc, ctx, s⟩ = .ok (.exit (.halted (.invalidOpcode .none) s)) := by
      unfold Jaune.step Jaune.Frame.Running.getOp; rw [hAt.getOp_invalid]
    exact jaune_run_step_exit hStep

/-- Exact reduction of `Jaune.Frame.run` at `0x15` (`ISZERO`). -/
theorem jaune_run_at_iszero {ctx : Jaune.CallContext} {pc : Nat} {s : Jaune.Frame.State}
    {rest : List UInt8} (hAt : CodeAt ctx.code pc (0x15 :: rest)) :
    match stepGlueIszero ctx s with
    | .error e => Jaune.Frame.run ⟨pc, ctx, s⟩ = .ok e
    | .ok s' => RunPrefix ⟨pc, ctx, s⟩ ⟨pc + 1, ctx, s'⟩ := by
  have hStep : Jaune.step ⟨pc, ctx, s⟩ = .ok (Jaune.Step.ofHalt (pc + 1) (Jaune.PlainOp.stepCore pc ctx s .iszero)) := by
    unfold Jaune.step Jaune.Frame.Running.getOp
    rw [hAt.getOp_iszero]
    rfl
  rw [plainOp_stepCore_pc_irrel .iszero (by decide) pc 0 ctx s] at hStep
  unfold stepGlueIszero
  cases hC : Jaune.PlainOp.stepCore 0 ctx s .iszero with
  | error e =>
    rcases e with ⟨r, t⟩
    rw [hC] at hStep
    exact jaune_run_step_exit hStep
  | ok s' =>
    rw [hC] at hStep
    exact RunPrefix.next hStep

/-- Exact reduction of `Jaune.Frame.run` at `PUSH2 target` (`0x61 hi lo`) for `target < 65536`. -/
theorem jaune_run_at_push2 {ctx : Jaune.CallContext} {pc target : Nat} {s : Jaune.Frame.State}
    {rest : List UInt8} (hAt : CodeAt ctx.code pc (encodePush2 target ++ rest))
    (hLt : target < 65536) :
    match stepGluePush2 s (Jaune.Nat.toU256 target) with
    | .error e => Jaune.Frame.run ⟨pc, ctx, s⟩ = .ok e
    | .ok s' => RunPrefix ⟨pc, ctx, s⟩ ⟨pc + 3, ctx, s'⟩ := by
  have hStep : Jaune.step ⟨pc, ctx, s⟩ =
      .ok (Jaune.Step.ofHalt (pc + 3)
        (s.liftMachine ((Jaune.NextOp.pushRow [UInt8.ofNat ((target / 256) % 256), UInt8.ofNat (target % 256)]).step
          ctx.block.rules.opcodes ⟨pc, ctx⟩))) := by
    unfold Jaune.step Jaune.Frame.Running.getOp
    rw [hAt.getOp_push2]
    rfl
  have hPushEq :
      s.liftMachine ((Jaune.NextOp.pushRow [UInt8.ofNat ((target / 256) % 256), UInt8.ofNat (target % 256)]).step
        ctx.block.rules.opcodes ⟨pc, ctx⟩) =
      match s.chargeGas Jaune.Gas.veryLow with
      | .error e => .error e
      | .ok s1 => s1.push (Jaune.Nat.toU256 target) := by
    rw [← encodePush2_decode_u256 hLt]
    unfold Jaune.Frame.State.liftMachine Jaune.NextOp.pushRow Jaune.WordRow.step
      Jaune.Frame.State.chargeGas Jaune.Frame.State.push Jaune.Machine.popWords
    simp only [List.isEmpty_cons, Bool.not_false, Bool.true_or, Bool.false_eq_true, ↓reduceIte,
      bind, Except.bind]
    cases hcg : s.machine.chargeGas Jaune.Gas.veryLow with
    | error e => rcases e with ⟨_, _⟩; simp [Jaune.Frame.State.liftMachine, hcg]
    | ok m1 =>
      simp only [Jaune.Frame.State.liftMachine, hcg, Jaune.Frame.State.withMachine]
  rw [hPushEq] at hStep
  unfold stepGluePush2
  cases hc : s.chargeGas Jaune.Gas.veryLow with
  | error e =>
    rcases e with ⟨r, t⟩
    rw [hc] at hStep
    exact jaune_run_step_exit hStep
  | ok s1 =>
    rw [hc] at hStep; dsimp only at hStep ⊢
    cases hp : s1.push (Jaune.Nat.toU256 target) with
    | error e =>
      rcases e with ⟨r, t⟩
      rw [hp] at hStep
      exact jaune_run_step_exit hStep
    | ok s2 =>
      rw [hp] at hStep
      exact RunPrefix.next hStep

/-- Exact reduction of `Jaune.Frame.run` at `0x5b` (`JUMPDEST`). -/
theorem jaune_run_at_jumpdest {ctx : Jaune.CallContext} {pc : Nat} {s : Jaune.Frame.State}
    {rest : List UInt8} (hAt : CodeAt ctx.code pc (0x5b :: rest)) :
    match stepGlueJumpdest s with
    | .error e => Jaune.Frame.run ⟨pc, ctx, s⟩ = .ok e
    | .ok s' => RunPrefix ⟨pc, ctx, s⟩ ⟨pc + 1, ctx, s'⟩ := by
  have hStep : Jaune.step ⟨pc, ctx, s⟩ = .ok (Jaune.Step.ofJump (Jaune.JumpOp.step ⟨pc, ctx, s⟩ .jumpdest)) := by
    unfold Jaune.step Jaune.Frame.Running.getOp; rw [hAt.getOp_jumpdest]
  unfold Jaune.JumpOp.step Jaune.JumpOp.stepCore at hStep
  simp only [bind, Except.bind] at hStep
  unfold stepGlueJumpdest
  cases hc : s.chargeGas Jaune.Gas.jumpdest with
  | error e => rcases e with ⟨r, t⟩; rw [hc] at hStep; exact jaune_run_step_exit hStep
  | ok s' => rw [hc] at hStep; exact RunPrefix.next hStep

/-- Exact reduction of `Jaune.Frame.run` at `0x56` (`JUMP`) to a valid `JUMPDEST` target `< 65536`. -/
theorem jaune_run_at_jump {ctx : Jaune.CallContext} {pc dest : Nat} {base : Jaune.Frame.State}
    {restStk : List Jaune.U256} {rest : List UInt8}
    (hAt : CodeAt ctx.code pc (0x56 :: rest))
    (hLt : dest < 65536) (hJmp : Jaune.jumpable ctx.code dest = true) :
    match stepGlueJump (setStateStack base (Jaune.Nat.toU256 dest :: restStk)) with
    | .error e => Jaune.Frame.run ⟨pc, ctx, setStateStack base (Jaune.Nat.toU256 dest :: restStk)⟩ = .ok e
    | .ok s' => RunPrefix ⟨pc, ctx, setStateStack base (Jaune.Nat.toU256 dest :: restStk)⟩
        ⟨dest, ctx, s'⟩ := by
  have hStep : Jaune.step ⟨pc, ctx, setStateStack base (Jaune.Nat.toU256 dest :: restStk)⟩ =
      .ok (Jaune.Step.ofJump (Jaune.JumpOp.step ⟨pc, ctx, setStateStack base (Jaune.Nat.toU256 dest :: restStk)⟩ .jump)) := by
    unfold Jaune.step Jaune.Frame.Running.getOp; rw [hAt.getOp_jump]
  unfold Jaune.JumpOp.step Jaune.JumpOp.stepCore at hStep
  simp only [bind, Except.bind, state_pop_setStateStack, toU256_toNat_of_lt_65536 hLt, hJmp,
    Jaune.Except.assert, ↓reduceIte] at hStep
  unfold stepGlueJump
  simp only [state_pop_setStateStack]
  cases hc : (setStateStack base restStk).chargeGas Jaune.Gas.mid with
  | error e => rcases e with ⟨r, t⟩; rw [hc] at hStep; exact jaune_run_step_exit hStep
  | ok s' => rw [hc] at hStep; exact RunPrefix.next hStep

/-- Exact reduction of `Jaune.Frame.run` at `0x57` (`JUMPI`) with a valid `JUMPDEST` target `< 65536`. -/
theorem jaune_run_at_jumpi {ctx : Jaune.CallContext} {pc dest : Nat} {base : Jaune.Frame.State}
    {cond : Jaune.U256} {restStk : List Jaune.U256} {rest : List UInt8}
    (hAt : CodeAt ctx.code pc (0x57 :: rest))
    (hLt : dest < 65536) (hJmp : Jaune.jumpable ctx.code dest = true) :
    match stepGlueJumpi (setStateStack base (Jaune.Nat.toU256 dest :: cond :: restStk)) with
    | .error e => Jaune.Frame.run ⟨pc, ctx, setStateStack base (Jaune.Nat.toU256 dest :: cond :: restStk)⟩ = .ok e
    | .ok (c, s') =>
        c = cond ∧
        RunPrefix ⟨pc, ctx, setStateStack base (Jaune.Nat.toU256 dest :: cond :: restStk)⟩
          ⟨if cond = 0 then pc + 1 else dest, ctx, s'⟩ := by
  have hStep : Jaune.step ⟨pc, ctx, setStateStack base (Jaune.Nat.toU256 dest :: cond :: restStk)⟩ =
      .ok (Jaune.Step.ofJump (Jaune.JumpOp.step ⟨pc, ctx, setStateStack base (Jaune.Nat.toU256 dest :: cond :: restStk)⟩ .jumpi)) := by
    unfold Jaune.step Jaune.Frame.Running.getOp; rw [hAt.getOp_jumpi]
  unfold Jaune.JumpOp.step Jaune.JumpOp.stepCore at hStep
  simp only [bind, Except.bind, state_pop_setStateStack, toU256_toNat_of_lt_65536 hLt, hJmp,
    Jaune.Except.assert, ↓reduceIte] at hStep
  unfold stepGlueJumpi
  simp only [state_pop_setStateStack]
  cases hc : (setStateStack base restStk).chargeGas Jaune.Gas.high with
  | error e => rcases e with ⟨r, t⟩; rw [hc] at hStep; exact jaune_run_step_exit hStep
  | ok s' =>
    rw [hc] at hStep
    by_cases hz : cond = 0
    · simp only [hz, ↓reduceIte] at hStep ⊢
      exact ⟨trivial, RunPrefix.next hStep⟩
    · simp only [hz, ↓reduceIte] at hStep ⊢
      exact ⟨trivial, RunPrefix.next hStep⟩

/-! ## 2. Subroutine Placement Invariant (`FnsAt`) & Compiler Layout Lemmas -/

/-- Every subroutine `i < rank` is well-checked, placed at `fnPc = fnOffsets.getD i 0 < 65536`,
    and laid out as `[0x5b] ++ emitStmt fnOffsets fn.body (fnPc + 1) ++ [0x56]` in `code`. -/
def FnsAt (code : ByteArray) (fns : Array EvmFn) (fnOffsets : Array Nat) (rank : Nat) : Prop :=
  ∀ i : Nat, i < rank →
    ∃ fn : EvmFn,
      fns[i]? = some fn ∧
      checkFnValid i fn = .ok () ∧
      let fnPc := fnOffsets.getD i 0
      fnPc < 65536 ∧
      Nonempty (CodeAt code fnPc ([0x5b] ++ emitStmt fnOffsets fn.body (fnPc + 1) ++ [0x56]))

theorem FnsAt.mono {code : ByteArray} {fns : Array EvmFn} {fnOffsets : Array Nat} {r₁ r₂ : Nat}
    (h : FnsAt code fns fnOffsets r₂) (hLe : r₁ ≤ r₂) : FnsAt code fns fnOffsets r₁ :=
  fun i hi => h i (Nat.lt_of_lt_of_le hi hLe)

theorem checkFnsAux_get (fns : Array EvmFn) :
    ∀ (k : Nat), checkFnsAux fns k = .ok () →
      ∀ i < k, ∃ fn, fns[i]? = some fn ∧ checkFnValid i fn = .ok ()
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, hOk, i, hi => by
    unfold checkFnsAux at hOk
    simp only [bind, Except.bind] at hOk
    cases hPrev : checkFnsAux fns k with
    | error _ => rw [hPrev] at hOk; cases hOk
    | ok u =>
      rw [hPrev] at hOk
      by_cases hEq : i = k
      · subst hEq
        cases hFn : fns[i]? with
        | none => rw [hFn] at hOk; cases hOk
        | some fn => rw [hFn] at hOk; exact ⟨fn, rfl, hOk⟩
      · exact checkFnsAux_get fns k hPrev i (by omega)

theorem emitFnsFrom_wfCode (fnOffsets : Array Nat) (fns : Array EvmFn) :
    ∀ (k : Nat) (pc : Nat),
      (∀ i, k ≤ i → i < fns.size → ∃ fn, fns[i]? = some fn ∧ checkFnValid i fn = .ok ()) →
      wfCode (emitFnsFrom fnOffsets (fns.toList.drop k) pc) = true := by
  intro k
  induction hRem : fns.size - k generalizing k with
  | zero =>
    intro pc _
    have hGe : fns.toList.length ≤ k := by rw [Array.length_toList]; omega
    rw [List.drop_eq_nil_of_le hGe]; rfl
  | succ rem ih =>
    intro pc hValid
    have hLt : k < fns.size := by omega
    obtain ⟨fn, hGet, hFnOk⟩ := hValid k (Nat.le_refl _) hLt
    have hDrop : fns.toList.drop k = fn :: fns.toList.drop (k + 1) := by
      have hGetList : fns.toList[k]? = some fn := by simpa [Array.getElem?_toList] using hGet
      have hLtL : k < fns.toList.length := by rw [Array.length_toList]; exact hLt
      rw [List.drop_eq_getElem_cons hLtL]
      have hEqFn : fns.toList[k]'hLtL = fn := by
        have := List.getElem?_eq_getElem hLtL
        rw [hGetList] at this
        exact Option.some.inj this.symm
      rw [hEqFn]
    rw [hDrop]
    unfold emitFnsFrom
    have hBodyWf : wfCode (emitStmt fnOffsets fn.body (pc + 1)) = true := by
      unfold checkFnValid at hFnOk
      simp only [bind, Except.bind] at hFnOk
      cases hChk : checkStmtStack k fn.body 0 with
      | error _ => rw [hChk] at hFnOk; cases hFnOk
      | ok out => exact emitStmt_wfCode fnOffsets fn.body 0 out hChk (pc + 1)
    have hOneWf : wfCode ([0x5b] ++ emitStmt fnOffsets fn.body (pc + 1) ++ [0x56]) = true :=
      wfCode_append (wfCode_append rfl hBodyWf) rfl
    apply wfCode_append hOneWf
    exact ih (k + 1) (by omega) (pc + fnByteSize fn) (fun i h1 h2 => hValid i (by omega) h2)

/-- Helper connecting `computeFnOffsets` (`foldl`) with list traversal `emitFnsFrom`. -/
private theorem foldl_fnOffsets_aux (xs : List EvmFn) (acc : Array Nat) (curPc : Nat) :
    let res := xs.foldl (fun (p : Array Nat × Nat) (fn : EvmFn) => (p.1.push p.2, p.2 + fnByteSize fn)) (acc, curPc)
    res.1.size = acc.size + xs.length ∧
    (∀ i < acc.size, res.1[i]? = acc[i]?) ∧
    (∀ j < xs.length, res.1[acc.size + j]? = some (curPc + (xs.take j).foldl (fun s fn => s + fnByteSize fn) 0)) := by
  induction xs generalizing acc curPc with
  | nil =>
    refine ⟨by simp, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | cons fn rest ih =>
    dsimp only [List.foldl]
    have hRec := ih (acc.push curPc) (curPc + fnByteSize fn)
    dsimp only at hRec ⊢
    refine ⟨by rw [hRec.1, Array.size_push]; simp only [List.length_cons]; omega, ?_, ?_⟩
    · intro i hi
      rw [hRec.2.1 i (by rw [Array.size_push]; omega), Array.getElem?_push_lt hi,
        Array.getElem?_eq_getElem hi]
    · intro j hj
      cases j with
      | zero =>
        simp only [Nat.add_zero, List.take_zero, List.foldl_nil]
        rw [hRec.2.1 acc.size (by rw [Array.size_push]; omega), Array.getElem?_push_size]
      | succ j' =>
        have hj' : j' < rest.length := by simp at hj; omega
        have hIdx : acc.size + (j' + 1) = (acc.push curPc).size + j' := by rw [Array.size_push]; omega
        rw [hIdx, hRec.2.2 j' hj']
        congr 1
        simp only [List.take_succ_cons, List.foldl_cons, Nat.zero_add]
        have hFoldAdd : ∀ (l : List EvmFn) (a : Nat),
            l.foldl (fun s f => s + fnByteSize f) a =
              a + l.foldl (fun s f => s + fnByteSize f) 0 := by
          intro l
          induction l with
          | nil => intro _; simp
          | cons f fs ihf =>
            intro a
            simp only [List.foldl_cons, Nat.zero_add]
            rw [ihf (a + fnByteSize f), ihf (fnByteSize f)]
            omega
        rw [hFoldAdd (rest.take j') (fnByteSize fn)]
        omega

private theorem emitFnsFrom_length_eq (fnOffsets : Array Nat) :
    ∀ (xs : List EvmFn) (pc : Nat),
      (emitFnsFrom fnOffsets xs pc).length = xs.foldl (fun s fn => s + fnByteSize fn) 0 := by
  intro xs
  induction xs with
  | nil => intro _; rfl
  | cons fn rest ih =>
    intro pc
    unfold emitFnsFrom
    simp only [List.length_append, List.length_cons, List.length_nil, emitStmt_length,
      List.foldl_cons, Nat.zero_add]
    rw [ih (pc + fnByteSize fn)]
    have hFoldAdd : ∀ (l : List EvmFn) (a : Nat),
        l.foldl (fun s f => s + fnByteSize f) a = a + l.foldl (fun s f => s + fnByteSize f) 0 := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons f fs ihf =>
        intro a
        simp only [List.foldl_cons, Nat.zero_add]
        rw [ihf (a + fnByteSize f), ihf (fnByteSize f)]
        omega
    rw [hFoldAdd rest (fnByteSize fn)]
    unfold fnByteSize
    omega

private theorem emitFnsFrom_split_at (fnOffsets : Array Nat) :
    ∀ (xs : List EvmFn) (pc i : Nat) (fn : EvmFn),
      xs[i]? = some fn →
      let off := pc + (xs.take i).foldl (fun s f => s + fnByteSize f) 0
      emitFnsFrom fnOffsets xs pc =
        emitFnsFrom fnOffsets (xs.take i) pc ++
          ([0x5b] ++ emitStmt fnOffsets fn.body (off + 1) ++ [0x56]) ++
          emitFnsFrom fnOffsets (xs.drop (i + 1)) (off + fnByteSize fn) := by
  intro xs
  induction xs with
  | nil => intro _ _ _ h; simp at h
  | cons f rest ih =>
    intro pc i fn hGet
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hGet
      subst hGet
      simp [emitFnsFrom, List.take_zero, List.drop_succ_cons, List.drop_zero]
    | succ i' =>
      simp only [List.getElem?_cons_succ] at hGet
      have hRec := ih (pc + fnByteSize f) i' fn hGet
      have hFoldAdd : ∀ (l : List EvmFn) (a : Nat),
          l.foldl (fun s g => s + fnByteSize g) a = a + l.foldl (fun s g => s + fnByteSize g) 0 := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons g gs ihg =>
          intro a; simp only [List.foldl_cons, Nat.zero_add]
          rw [ihg (a + fnByteSize g), ihg (fnByteSize g)]; omega
      have hOffEq : pc + (f :: rest.take i').foldl (fun s g => s + fnByteSize g) 0 =
          (pc + fnByteSize f) + (rest.take i').foldl (fun s g => s + fnByteSize g) 0 := by
        simp only [List.foldl_cons, Nat.zero_add, hFoldAdd (rest.take i') (fnByteSize f)]
        omega
      dsimp only at hRec ⊢
      rw [List.take_succ_cons, List.drop_succ_cons, hOffEq]
      simp only [emitFnsFrom]
      rw [hRec]
      simp [List.append_assoc]

def CodeAt.ofFull {bs : List UInt8} (hWf : wfCode bs = true) (hCap : bs.length ≤ maxCodeSize) :
    CodeAt (ByteArray.mk bs.toArray) 0 bs where
  pre     := []
  suf     := []
  eqBytes := by simp
  preLen  := rfl
  noPush  := rfl
  wfFrag  := hWf
  sizeCap := by change bs.toArray.size ≤ maxCodeSize; simpa using hCap

def CodeAt.left {code : ByteArray} {pc : Nat} {a b : List UInt8}
    (h : CodeAt code pc (a ++ b)) (hwa : wfCode a = true) : CodeAt code pc a :=
  let h' : CodeAt code pc ([] ++ a ++ b) := h
  by simpa using h'.sub rfl hwa

def CodeAt.right {code : ByteArray} {pc : Nat} {a b : List UInt8}
    (h : CodeAt code pc (a ++ b)) (hwa : wfCode a = true) (hwb : wfCode b = true) :
    CodeAt code (pc + a.length) b :=
  let h' : CodeAt code pc (a ++ b ++ []) := by simpa using h
  h'.sub hwa hwb

/-- Build `FnsAt` for all subroutines in a compiled `EvmProg`. -/
theorem fnsAt_of_compile {prog : EvmProg} {code : ByteArray}
    (hComp : prog.compile = .ok code) :
    let mainStopSize := stmtByteSize prog.main + 1
    let fnOffsets := computeFnOffsets mainStopSize prog.fns
    FnsAt code prog.fns fnOffsets prog.fns.size ∧
    Nonempty (CodeAt code 0 (emitStmt fnOffsets prog.main 0 ++ [0x00])) := by
  unfold EvmProg.compile checkProgValid at hComp
  simp only [bind, Except.bind] at hComp
  cases hFnsOk : checkFnsAux prog.fns prog.fns.size with
  | error _ => rw [hFnsOk] at hComp; cases hComp
  | ok _ =>
    rw [hFnsOk] at hComp
    cases hMainOk : checkStmtStack prog.fns.size prog.main 0 with
    | error _ => rw [hMainOk] at hComp; cases hComp
    | ok mainOut =>
      rw [hMainOk] at hComp
      dsimp only at hComp
      have hNotStk : ¬ maxStackDepth < progMaxStackDepth prog := by
        intro hStk; simp only [hStk, ↓reduceIte] at hComp; cases hComp
      simp only [hNotStk, ↓reduceIte] at hComp
      let mainStopSize := stmtByteSize prog.main + 1
      let fnOffsets := computeFnOffsets mainStopSize prog.fns
      let mainBytes := emitStmt fnOffsets prog.main 0 ++ [0x00]
      let fnBytes := emitFnsFrom fnOffsets prog.fns.toList mainStopSize
      by_cases hCap : maxCodeSize < (mainBytes ++ fnBytes).length
      · have hCap' : maxCodeSize < ((emitStmt (computeFnOffsets (stmtByteSize prog.main + 1) prog.fns) prog.main 0 ++ [0x00]) ++
            emitFnsFrom (computeFnOffsets (stmtByteSize prog.main + 1) prog.fns) prog.fns.toList (stmtByteSize prog.main + 1)).length := hCap
        simp only [hCap', ↓reduceIte] at hComp; cases hComp
      · have hCap' : ¬ maxCodeSize < ((emitStmt (computeFnOffsets (stmtByteSize prog.main + 1) prog.fns) prog.main 0 ++ [0x00]) ++
            emitFnsFrom (computeFnOffsets (stmtByteSize prog.main + 1) prog.fns) prog.fns.toList (stmtByteSize prog.main + 1)).length := hCap
        simp only [hCap', ↓reduceIte, Except.ok.injEq] at hComp
        subst hComp
        have hSizeCap : (mainBytes ++ fnBytes).length ≤ maxCodeSize := by omega
        have hMainWf : wfCode mainBytes = true :=
          wfCode_append (emitStmt_wfCode fnOffsets prog.main 0 mainOut hMainOk 0) rfl
        have hMainLen : mainBytes.length = mainStopSize := by
          simp [mainBytes, mainStopSize, emitStmt_length]
        have hAllFnsValid := checkFnsAux_get prog.fns prog.fns.size hFnsOk
        have hFnBytesWf : wfCode fnBytes = true := by
          have := emitFnsFrom_wfCode fnOffsets prog.fns 0 mainStopSize (fun i _ h2 => hAllFnsValid i h2)
          simpa [fnBytes] using this
        have hFullCode : CodeAt (ByteArray.mk (mainBytes ++ fnBytes).toArray) 0 (mainBytes ++ fnBytes) :=
          CodeAt.ofFull (wfCode_append hMainWf hFnBytesWf) hSizeCap
        have hMainAt : CodeAt (ByteArray.mk (mainBytes ++ fnBytes).toArray) 0 mainBytes :=
          hFullCode.left hMainWf
        have hFnsBlockAt : CodeAt (ByteArray.mk (mainBytes ++ fnBytes).toArray) mainStopSize fnBytes := by
          have hR := hFullCode.right hMainWf hFnBytesWf
          simpa [hMainLen] using hR
        refine ⟨?_, ⟨hMainAt⟩⟩
        intro i hi
        obtain ⟨fn, hGet, hFnOk⟩ := hAllFnsValid i hi
        have hOffInfo := foldl_fnOffsets_aux prog.fns.toList #[] mainStopSize
        dsimp only at hOffInfo
        have hFoldEq : fnOffsets = (prog.fns.toList.foldl (fun (p : Array Nat × Nat) (fn : EvmFn) =>
            (p.1.push p.2, p.2 + fnByteSize fn)) (#[], mainStopSize)).1 := by
          unfold fnOffsets computeFnOffsets
          rw [Array.foldl_toList]
        have hOffAtI : fnOffsets.getD i 0 =
            mainStopSize + (prog.fns.toList.take i).foldl (fun s f => s + fnByteSize f) 0 := by
          have hiL : i < prog.fns.toList.length := by rw [Array.length_toList]; exact hi
          have hGetOff := hOffInfo.2.2 i hiL
          simp only [Array.size_empty, Nat.zero_add] at hGetOff
          rw [← hFoldEq] at hGetOff
          have hSzOff : i < fnOffsets.size := by
            rw [hFoldEq, hOffInfo.1]
            simp only [Array.size_empty, Nat.zero_add]
            exact hiL
          unfold Array.getD
          rw [dite_eq_left hSzOff]
          have hSome : fnOffsets[i]? = some (fnOffsets[i]'hSzOff) := Array.getElem?_eq_getElem hSzOff
          rw [hGetOff] at hSome
          exact Option.some.inj hSome.symm
        have hGetList : prog.fns.toList[i]? = some fn := by simpa [Array.getElem?_toList] using hGet
        have hSplit := emitFnsFrom_split_at fnOffsets prog.fns.toList mainStopSize i fn hGetList
        dsimp only at hSplit
        let preFns := emitFnsFrom fnOffsets (prog.fns.toList.take i) mainStopSize
        let midFn := [0x5b] ++ emitStmt fnOffsets fn.body
          (mainStopSize + (prog.fns.toList.take i).foldl (fun s f => s + fnByteSize f) 0 + 1) ++ [0x56]
        let sufFns := emitFnsFrom fnOffsets (prog.fns.toList.drop (i + 1))
          (mainStopSize + (prog.fns.toList.take i).foldl (fun s f => s + fnByteSize f) 0 + fnByteSize fn)
        have hPreWf : wfCode preFns = true := by
          have hTake : ∀ (m : Nat), m ≤ prog.fns.size →
              wfCode (emitFnsFrom fnOffsets (prog.fns.toList.take m) mainStopSize) = true := by
            intro m hm
            have hAux : ∀ (xs : List EvmFn) (k pc : Nat),
                (∀ j, j < xs.length → ∃ f, xs[j]? = some f ∧ checkFnValid (k + j) f = .ok ()) →
                wfCode (emitFnsFrom fnOffsets xs pc) = true := by
              intro xs
              induction xs with
              | nil => intro _ _ _; rfl
              | cons f rest ihr =>
                intro k pc hV
                obtain ⟨f', hf', hOkF⟩ := hV 0 (by simp)
                simp only [List.getElem?_cons_zero, Option.some.injEq, Nat.add_zero] at hf' hOkF
                subst hf'
                unfold emitFnsFrom
                have hBWf : wfCode (emitStmt fnOffsets f.body (pc + 1)) = true := by
                  unfold checkFnValid at hOkF; simp only [bind, Except.bind] at hOkF
                  cases hC : checkStmtStack k f.body 0 with
                  | error _ => rw [hC] at hOkF; cases hOkF
                  | ok o => exact emitStmt_wfCode fnOffsets f.body 0 o hC (pc + 1)
                exact wfCode_append (wfCode_append (wfCode_append rfl hBWf) rfl)
                  (ihr (k + 1) (pc + fnByteSize f) (fun j hj => by
                    obtain ⟨g, hg, hOkG⟩ := hV (j + 1) (by simp; omega)
                    refine ⟨g, by simpa using hg, ?_⟩
                    rwa [show k + (j + 1) = k + 1 + j by omega] at hOkG))
            apply hAux _ 0 mainStopSize
            intro j hj
            have hjI : j < m := by simp [List.length_take] at hj; omega
            have hjSz : j < prog.fns.size := Nat.lt_of_lt_of_le hjI hm
            obtain ⟨f, hf, hOkF⟩ := hAllFnsValid j hjSz
            refine ⟨f, ?_, by simpa using hOkF⟩
            rw [List.getElem?_take_of_lt hjI]
            simpa [Array.getElem?_toList] using hf
          exact hTake i (Nat.le_of_lt hi)
        have hMidWf : wfCode midFn = true := by
          have hBWf : ∀ pc, wfCode (emitStmt fnOffsets fn.body pc) = true := by
            intro pc
            unfold checkFnValid at hFnOk; simp only [bind, Except.bind] at hFnOk
            cases hC : checkStmtStack i fn.body 0 with
            | error _ => rw [hC] at hFnOk; cases hFnOk
            | ok o => exact emitStmt_wfCode fnOffsets fn.body 0 o hC pc
          exact wfCode_append (wfCode_append rfl (hBWf _)) rfl
        have hSufWf : wfCode sufFns = true := by
          exact emitFnsFrom_wfCode fnOffsets prog.fns (i + 1) _ (fun j h1 h2 => hAllFnsValid j h2)
        have hFnsAtSplit : CodeAt (ByteArray.mk (mainBytes ++ fnBytes).toArray) mainStopSize
            ((preFns ++ midFn) ++ sufFns) := by
          simpa [fnBytes, hSplit, preFns, midFn, sufFns] using hFnsBlockAt
        have hPreMid := hFnsAtSplit.left (wfCode_append hPreWf hMidWf)
        have hMidAt := hPreMid.right hPreWf hMidWf
        have hPreLen : preFns.length = (prog.fns.toList.take i).foldl (fun s f => s + fnByteSize f) 0 :=
          emitFnsFrom_length_eq fnOffsets (prog.fns.toList.take i) mainStopSize
        have hMidAtOff : CodeAt (ByteArray.mk (mainBytes ++ fnBytes).toArray) (fnOffsets.getD i 0)
            ([0x5b] ++ emitStmt fnOffsets fn.body (fnOffsets.getD i 0 + 1) ++ [0x56]) := by
          rw [hOffAtI]
          simpa [hPreLen, midFn] using hMidAt
        have hLt65536 : fnOffsets.getD i 0 < 65536 := by
          have h := hMidAtOff.offset_lt_65536
          omega
        exact ⟨fn, hGet, hFnOk, hLt65536, ⟨hMidAtOff⟩⟩

end Dreggference.Evm
