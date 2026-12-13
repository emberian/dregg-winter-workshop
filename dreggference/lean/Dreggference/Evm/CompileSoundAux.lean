-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.Dsl

/-!
# `Jaune`-Backed Compiler Soundness Support Lemmas (`Dreggference.Evm.CompileSoundAux`)

Core foundations for proving `EvmProg.compile` directly against `emberian/jaune` (`Jaune.Frame.run`
and `Jaune.settle`):
1. `StateObsEq`, `ExitObsEq`, `ExitObsEq.settle_eq` (exact settled `Frame.Result` equality `=`),
   and `StateSuffixRel` (single-base stack-suffix witness `∃ base, s₁ = setStateStack base ...`).
2. `wfCode`, `PUSH2` decoding, `CodeAt` over `Jaune.noPushBefore`, `CodeAt.jumpable`, and
   `CodeAt.getOp_*` for every compiled instruction.
3. Gas-measure monotonicity (`evalStmt_gasMeasure_le`) backed by `Jaune`'s own `step_gasBound` and
   `settledGasLe`.
-/

namespace Dreggference.Evm

set_option autoImplicit false

/-! ## 1. Observable State & Exit Equivalence (`StateObsEq`, `ExitObsEq`, `StateSuffixRel`) -/

/-- Exact equality of every observable component of `Jaune.Frame.State` (everything except
    `machine.stack`, which is discarded on frame settlement). -/
structure StateObsEq (s₁ s₂ : Jaune.Frame.State) : Prop where
  memory     : s₁.machine.memory = s₂.machine.memory
  gasLeft    : s₁.machine.gasLeft = s₂.machine.gasLeft
  stateGas   : s₁.machine.stateGas = s₂.machine.stateGas
  returnData : s₁.machine.returnData = s₂.machine.returnData
  world      : s₁.world = s₂.world
  substate   : s₁.substate = s₂.substate
  trail      : s₁.trail = s₂.trail

theorem StateObsEq.refl (s : Jaune.Frame.State) : StateObsEq s s :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem StateObsEq.symm {s₁ s₂ : Jaune.Frame.State} (h : StateObsEq s₁ s₂) : StateObsEq s₂ s₁ :=
  ⟨h.memory.symm, h.gasLeft.symm, h.stateGas.symm, h.returnData.symm,
   h.world.symm, h.substate.symm, h.trail.symm⟩

theorem StateObsEq.trans {s₁ s₂ s₃ : Jaune.Frame.State}
    (h₁ : StateObsEq s₁ s₂) (h₂ : StateObsEq s₂ s₃) : StateObsEq s₁ s₃ :=
  ⟨h₁.memory.trans h₂.memory, h₁.gasLeft.trans h₂.gasLeft, h₁.stateGas.trans h₂.stateGas,
   h₁.returnData.trans h₂.returnData, h₁.world.trans h₂.world,
   h₁.substate.trans h₂.substate, h₁.trail.trans h₂.trail⟩

theorem StateObsEq.of_setStateStack (s : Jaune.Frame.State) (stk₁ stk₂ : List Jaune.U256) :
    StateObsEq (setStateStack s stk₁) (setStateStack s stk₂) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

@[simp] theorem setStateStack_setStateStack (s : Jaune.Frame.State) (stk₁ stk₂ : List Jaune.U256) :
    setStateStack (setStateStack s stk₁) stk₂ = setStateStack s stk₂ := rfl

@[simp] theorem setStateStack_self (s : Jaune.Frame.State) :
    setStateStack s s.machine.stack = s := by
  rcases s with ⟨⟨_, _, _, _, _⟩, _, _, _⟩; rfl

@[simp] theorem setStateStack_stack (s : Jaune.Frame.State) (stk : List Jaune.U256) :
    (setStateStack s stk).machine.stack = stk := rfl

@[simp] theorem padHiddenStack_zero (s : Jaune.Frame.State) :
    padHiddenStack 0 s = s := by
  unfold padHiddenStack; simp

@[simp] theorem stripHiddenStack_zero (s : Jaune.Frame.State) :
    stripHiddenStack 0 s = s := by
  unfold stripHiddenStack; simp

theorem strip_padHiddenStack (hidden : Nat) (s : Jaune.Frame.State) :
    stripHiddenStack hidden (padHiddenStack hidden s) = s := by
  unfold stripHiddenStack padHiddenStack
  simp only [setStateStack_setStateStack, setStateStack_stack, List.length_append,
    List.length_replicate, Nat.add_sub_cancel, List.take_left, setStateStack_self]

/-- Single-base stack-suffix relation: `s₁` and `s₂` are identical in every observable field and
    have stacks `localStk ++ below₁` and `localStk ++ below₂`. -/
def StateSuffixRel (localStk below₁ below₂ : List Jaune.U256)
    (s₁ s₂ : Jaune.Frame.State) : Prop :=
  ∃ base : Jaune.Frame.State,
    s₁ = setStateStack base (localStk ++ below₁) ∧
    s₂ = setStateStack base (localStk ++ below₂)

theorem StateSuffixRel.obsEq {loc b₁ b₂ s₁ s₂} (h : StateSuffixRel loc b₁ b₂ s₁ s₂) :
    StateObsEq s₁ s₂ := by
  rcases h with ⟨base, rfl, rfl⟩
  exact StateObsEq.of_setStateStack base _ _

/-- Observable equivalence of raw `Jaune.Frame.run` exits. -/
def ExitObsEq : Except Jaune.Fault Jaune.Frame.Exit → Except Jaune.Fault Jaune.Frame.Exit → Prop
  | .error f₁, .error f₂ => f₁ = f₂
  | .ok (.finished o₁ s₁), .ok (.finished o₂ s₂) => o₁ = o₂ ∧ StateObsEq s₁ s₂
  | .ok (.reverted o₁ s₁), .ok (.reverted o₂ s₂) => o₁ = o₂ ∧ StateObsEq s₁ s₂
  | .ok (.halted r₁ s₁), .ok (.halted r₂ s₂) => r₁ = r₂ ∧ StateObsEq s₁ s₂
  | _, _ => False

theorem ExitObsEq.refl : ∀ e, ExitObsEq e e
  | .error _ => rfl
  | .ok (.finished _ s) => ⟨rfl, StateObsEq.refl s⟩
  | .ok (.reverted _ s) => ⟨rfl, StateObsEq.refl s⟩
  | .ok (.halted _ s) => ⟨rfl, StateObsEq.refl s⟩

theorem ExitObsEq.symm {e₁ e₂} (h : ExitObsEq e₁ e₂) : ExitObsEq e₂ e₁ := by
  cases e₁ with
  | error f₁ =>
    cases e₂ with
    | error f₂ => exact Eq.symm h
    | ok _ => exact False.elim h
  | ok x₁ =>
    cases e₂ with
    | error _ => cases x₁ <;> exact False.elim h
    | ok x₂ =>
      cases x₁ <;> cases x₂ <;> first | exact False.elim h | exact ⟨h.1.symm, h.2.symm⟩

theorem ExitObsEq.trans {e₁ e₂ e₃} (h₁ : ExitObsEq e₁ e₂) (h₂ : ExitObsEq e₂ e₃) : ExitObsEq e₁ e₃ := by
  cases e₁ with
  | error _ =>
    cases e₂ with
    | error _ =>
      cases e₃ with
      | error _ => exact Eq.trans h₁ h₂
      | ok _ => exact False.elim h₂
    | ok _ => exact False.elim h₁
  | ok x₁ =>
    cases e₂ with
    | error _ => cases x₁ <;> exact False.elim h₁
    | ok x₂ =>
      cases e₃ with
      | error _ => cases x₁ <;> cases x₂ <;> exact False.elim h₂
      | ok x₃ =>
        cases x₁ <;> cases x₂ <;> cases x₃ <;>
          first | exact False.elim h₁ | exact False.elim h₂ | exact ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩

theorem StateObsEq.eq_setStateStack {s₁ s₂ : Jaune.Frame.State} (h : StateObsEq s₁ s₂) :
    s₂ = setStateStack s₁ s₂.machine.stack := by
  rcases s₁ with ⟨⟨_, _, _, _, _⟩, _, _, _⟩
  rcases s₂ with ⟨⟨_, _, _, _, _⟩, _, _, _⟩
  rcases h with ⟨hmem, hg, hsg, hrd, hw, hsub, htr⟩
  dsimp only at hmem hg hsg hrd hw hsub htr
  subst hmem; subst hg; subst hsg; subst hrd; subst hw; subst hsub; subst htr
  rfl

theorem chargeGas_setStateStack (s : Jaune.Frame.State) (stk : List Jaune.U256) (n : Nat) :
    (setStateStack s stk).chargeGas n =
      match s.chargeGas n with
      | .ok t => .ok (setStateStack t stk)
      | .error (r, t) => .error (r, setStateStack t stk) := by
  rcases s with ⟨⟨_, _, g, _, _⟩, _, _, _⟩
  unfold setStateStack Jaune.Frame.State.chargeGas Jaune.Frame.State.liftMachine
    Jaune.Machine.chargeGas Jaune.Frame.State.withMachine
  dsimp only
  cases Jaune.safeSub g n <;> rfl

theorem chargeStateGas_setStateStack (s : Jaune.Frame.State) (stk : List Jaune.U256) (n : Nat) :
    (setStateStack s stk).chargeStateGas n =
      match s.chargeStateGas n with
      | .ok t => .ok (setStateStack t stk)
      | .error (r, t) => .error (r, setStateStack t stk) := by
  rcases s with ⟨⟨_, _, g, sg, _⟩, _, _, _⟩
  unfold setStateStack Jaune.Frame.State.chargeStateGas Jaune.Frame.State.liftMachine
    Jaune.Machine.chargeStateGas Jaune.Frame.State.withMachine
  dsimp only
  by_cases h1 : n ≤ sg.left
  · simp [h1]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : n - sg.left ≤ g
    · simp [h2]
    · simp [h2]

theorem setCode_setStateStack (s : Jaune.Frame.State) (stk : List Jaune.U256)
    (addr : Jaune.Address) (c : ByteArray) :
    (setStateStack s stk).setCode addr c = setStateStack (s.setCode addr c) stk := by
  rcases s with ⟨⟨_, _, _, _, _⟩, _, _, _⟩
  rfl

private theorem chargeDeposit_setStateStack (rules : Jaune.ForkRules) (out : Jaune.Bytes)
    (s : Jaune.Frame.State) (stk : List Jaune.U256) :
    Jaune.chargeDeposit rules out (setStateStack s stk) =
      match Jaune.chargeDeposit rules out s with
      | .ok t => .ok (setStateStack t stk)
      | .error (r, t) => .error (r, setStateStack t stk) := by
  have hCTS : ∀ (bs : Jaune.Bytes),
      ((setStateStack s stk).chargeGas (bs.length * Jaune.Gas.codeDeposit) >>= fun s' =>
        if rules.code.maxCodeSize < bs.length then .error (.outOfGas .none, s') else .ok s') =
      match (s.chargeGas (bs.length * Jaune.Gas.codeDeposit) >>= fun s' =>
        if rules.code.maxCodeSize < bs.length then .error (.outOfGas .none, s') else .ok s') with
      | .ok t => .ok (setStateStack t stk)
      | .error (r, t) => .error (r, setStateStack t stk) := by
    intro bs
    rw [chargeGas_setStateStack]
    cases s.chargeGas (bs.length * Jaune.Gas.codeDeposit) with
    | error e => rcases e with ⟨_, _⟩; rfl
    | ok t =>
      simp only [bind, Except.bind]
      split <;> rfl
  unfold Jaune.chargeDeposit
  cases rules.stateGas with
  | none =>
    dsimp only
    split
    · cases rules.creation.rejectReservedFirstByte
      · exact hCTS _
      · rfl
    · exact hCTS _
  | some st =>
    have hBody : ∀ (bs : Jaune.Bytes),
        (if rules.code.maxCodeSize < bs.length then .error (.outOfGas .none, setStateStack s stk)
         else (setStateStack s stk).chargeGas (Jaune.Gas.keccak256Word * Jaune.ceilDiv bs.length 32) >>=
           fun s' => s'.chargeStateGas (bs.length * st.costPerStateByte)) =
        match (if rules.code.maxCodeSize < bs.length then .error (.outOfGas .none, s)
               else s.chargeGas (Jaune.Gas.keccak256Word * Jaune.ceilDiv bs.length 32) >>=
                 fun s' => s'.chargeStateGas (bs.length * st.costPerStateByte)) with
        | .ok t => .ok (setStateStack t stk)
        | .error (r, t) => .error (r, setStateStack t stk) := by
      intro bs
      by_cases hSz : rules.code.maxCodeSize < bs.length
      · simp only [hSz, ↓reduceIte]
      · simp only [hSz, ↓reduceIte]
        rw [chargeGas_setStateStack]
        cases s.chargeGas (Jaune.Gas.keccak256Word * Jaune.ceilDiv bs.length 32) with
        | error e => rcases e with ⟨_, _⟩; rfl
        | ok t =>
          simp only [bind, Except.bind]
          rw [chargeStateGas_setStateStack]
    dsimp only
    split
    · rfl
    · exact hBody _

private theorem depositCode_obsEq {rules : Jaune.ForkRules} {addr : Jaune.Address}
    {out : Jaune.Bytes} {s₁ s₂ : Jaune.Frame.State} (h : StateObsEq s₁ s₂) :
    match Jaune.depositCode rules addr out s₁, Jaune.depositCode rules addr out s₂ with
    | .ok t₁, .ok t₂ => StateObsEq t₁ t₂
    | .error (r₁, t₁), .error (r₂, t₂) => r₁ = r₂ ∧ StateObsEq t₁ t₂
    | _, _ => False := by
  rw [h.eq_setStateStack]
  unfold Jaune.depositCode
  rw [chargeDeposit_setStateStack]
  cases Jaune.chargeDeposit rules out s₁ with
  | ok t =>
    simp only [Except.map, setCode_setStateStack]
    have h1 := StateObsEq.of_setStateStack (t.setCode addr ⟨⟨out⟩⟩) (t.setCode addr ⟨⟨out⟩⟩).machine.stack s₂.machine.stack
    rw [setStateStack_self] at h1
    exact h1
  | error e =>
    rcases e with ⟨r, t⟩
    change r = r ∧ StateObsEq t (setStateStack t s₂.machine.stack)
    exact ⟨rfl, by
      have h1 := StateObsEq.of_setStateStack t t.machine.stack s₂.machine.stack
      rw [setStateStack_self] at h1
      exact h1⟩

/-- **Exact Settlement Theorem:** Observably equivalent raw exits settle to **propositionally
    identical (`=`)** `Jaune.Frame.Result`s (exact output, gas, stateGas, world, substate, trail). -/
theorem ExitObsEq.settle_eq (f : Jaune.Frame) {e₁ e₂ : Except Jaune.Fault Jaune.Frame.Exit}
    (h : ExitObsEq e₁ e₂) :
    (e₁ >>= Jaune.settle f) = (e₂ >>= Jaune.settle f) := by
  cases e₁ with
  | error f₁ =>
    cases e₂ with
    | error f₂ => rw [h]
    | ok _ => exact False.elim h
  | ok x₁ =>
    cases e₂ with
    | error _ => cases x₁ <;> exact False.elim h
    | ok x₂ =>
      simp only [bind, Except.bind]
      cases x₁ with
      | finished o₁ s₁ =>
        cases x₂ with
        | finished o₂ s₂ =>
          rcases h with ⟨rfl, hObs⟩
          unfold Jaune.settle
          dsimp only
          have hTouch : StateObsEq
              (s₁.recordTouch f.message.context.block.rules true f.message.context.recipient)
              (s₂.recordTouch f.message.context.block.rules true f.message.context.recipient) := by
            rcases s₁ with ⟨⟨_, _, _, _, _⟩, _, _, _⟩
            rcases s₂ with ⟨⟨_, _, _, _, _⟩, _, _, _⟩
            rcases hObs with ⟨hmem, hg, hsg, hrd, hw, hsub, htr⟩
            dsimp only at hmem hg hsg hrd hw hsub htr
            subst hmem; subst hg; subst hsg; subst hrd; subst hw; subst hsub; subst htr
            unfold Jaune.Frame.State.recordTouch
            repeat' split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          cases f.message.kind with
          | call =>
            rcases hTouch with ⟨_, hg, hsg, _, hw, hsub, htr⟩
            simp only [Jaune.Frame.Result.ofSuccess, hg, hsg, hw, hsub, htr]
          | create =>
            have hDep := depositCode_obsEq
              (rules := f.message.context.block.rules) (addr := f.message.context.recipient)
              (out := o₁) hTouch
            cases hd₁ : Jaune.depositCode f.message.context.block.rules f.message.context.recipient o₁
              (s₁.recordTouch f.message.context.block.rules true f.message.context.recipient) with
            | ok t₁ =>
              cases hd₂ : Jaune.depositCode f.message.context.block.rules f.message.context.recipient o₁
                (s₂.recordTouch f.message.context.block.rules true f.message.context.recipient) with
              | ok t₂ =>
                rw [hd₁, hd₂] at hDep
                rcases hDep with ⟨_, hg, hsg, _, hw, hsub, htr⟩
                simp only [Jaune.Frame.Result.ofSuccess, hg, hsg, hw, hsub, htr]
              | error _ => rw [hd₁, hd₂] at hDep; exact False.elim hDep
            | error err₁ =>
              cases hd₂ : Jaune.depositCode f.message.context.block.rules f.message.context.recipient o₁
                (s₂.recordTouch f.message.context.block.rules true f.message.context.recipient) with
              | ok _ => rw [hd₁, hd₂] at hDep; exact False.elim hDep
              | error err₂ =>
                rw [hd₁, hd₂] at hDep
                rcases err₁ with ⟨r₁, t₁⟩; rcases err₂ with ⟨r₂, t₂⟩
                rcases hDep with ⟨rfl, hObsT⟩
                rcases hObsT with ⟨_, _, hsg, _, _, hsub, htr⟩
                dsimp only
                cases f.message.context.block.rules.stateGas <;>
                  simp only [Jaune.Machine.forfeitRemainingGas, Jaune.Machine.restoreStateGas,
                    hsg, hsub, htr]
        | reverted _ _ => exact False.elim h
        | halted _ _ => exact False.elim h
      | reverted o₁ s₁ =>
        cases x₂ with
        | reverted o₂ s₂ =>
          rcases h with ⟨rfl, hObs⟩
          unfold Jaune.settle
          dsimp only
          rcases hObs with ⟨_, hg, hsg, _, _, hsub, htr⟩
          cases f.message.context.block.rules.stateGas <;>
            simp only [Jaune.Machine.restoreStateGas, hg, hsg, hsub, htr]
        | finished _ _ => exact False.elim h
        | halted _ _ => exact False.elim h
      | halted r₁ s₁ =>
        cases x₂ with
        | halted r₂ s₂ =>
          rcases h with ⟨rfl, hObs⟩
          unfold Jaune.settle
          dsimp only
          rcases hObs with ⟨_, _, hsg, _, _, hsub, htr⟩
          cases f.message.context.block.rules.stateGas <;>
            simp only [Jaune.Machine.forfeitRemainingGas, Jaune.Machine.restoreStateGas,
              hsg, hsub, htr]
        | finished _ _ => exact False.elim h
        | reverted _ _ => exact False.elim h

/-! ## 2. Well-Formed Code (`wfCode`), `PUSH2` Decoding & `CodeAt` Over `Jaune` -/

def wfCodeAux : Nat → List UInt8 → Bool
  | 0, [] => true
  | 0, b :: rest =>
      if 0x60 ≤ b && b ≤ 0x7f then
        wfCodeAux ((b - 0x5f).toNat) rest
      else
        wfCodeAux 0 rest
  | _ + 1, [] => false
  | k + 1, _ :: rest => wfCodeAux k rest

def wfCode (bs : List UInt8) : Bool := wfCodeAux 0 bs

private theorem wfCodeAux_append :
    ∀ (k : Nat) (a b : List UInt8), wfCodeAux k a = true → wfCodeAux k (a ++ b) = wfCodeAux 0 b
  | 0, [], _, _ => rfl
  | 0, x :: xs, b, h => by
      simp only [wfCodeAux, List.cons_append] at h ⊢
      by_cases hp : (0x60 ≤ x && x ≤ 0x7f) = true
      · simp only [hp, ↓reduceIte] at h ⊢
        exact wfCodeAux_append _ xs b h
      · simp only [hp, Bool.false_eq_true, ↓reduceIte] at h ⊢
        exact wfCodeAux_append 0 xs b h
  | _ + 1, [], _, h => by simp [wfCodeAux] at h
  | k + 1, _ :: xs, b, h => by
      simp only [wfCodeAux, List.cons_append] at h ⊢
      exact wfCodeAux_append k xs b h

theorem wfCode_append {a b : List UInt8} (ha : wfCode a = true) (hb : wfCode b = true) :
    wfCode (a ++ b) = true := by
  unfold wfCode at ha hb ⊢
  rw [wfCodeAux_append 0 a b ha, hb]

theorem encodePush2_length (target : Nat) : (encodePush2 target).length = 3 := rfl
theorem encodePush2_wfCode (target : Nat) : wfCode (encodePush2 target) = true := rfl

theorem encodePush2_decode_u256 {target : Nat} (hLt : target < 65536) :
    Jaune.Bytes.toU256 [UInt8.ofNat ((target / 256) % 256), UInt8.ofNat (target % 256)] =
      Jaune.Nat.toU256 target := by
  have h1 : (target / 256) % 256 = target / 256 := Nat.mod_eq_of_lt (by omega)
  rw [h1]
  have hEq := Jaune.List.toU256_pair target hLt
  have hShift : target >>> 8 = target / 256 := Nat.shiftRight_eq_div_pow target 8
  rw [hShift] at hEq
  have hb0 : UInt8.ofNat (target / 256) = (target / 256).toUInt8 := rfl
  have hb1 : UInt8.ofNat (target % 256) = target.toUInt8 := by
    apply UInt8.toNat_inj.mp
    simp [UInt8.toNat_ofNat', Nat.toUInt8]
  rw [hb0, hb1]
  exact hEq

theorem toU256_toNat_of_lt_65536 {target : Nat} (hLt : target < 65536) :
    (Jaune.Nat.toU256 target).toNat = target := by
  apply Jaune.U256.toNat_toU256_of_lt
  have : (65536 : Nat) < 2 ^ 256 := by decide
  omega

theorem isAllowedCoreOp_props {op : UInt8} (h : isAllowedCoreOp op = true) :
    (0x60 ≤ op && op ≤ 0x7f) = false ∧
    (op == 0xe6) = false ∧ (op == 0xe7) = false ∧ (op == 0xe8) = false ∧
    (op == 0x00) = false ∧ (op == 0x56) = false ∧ (op == 0x57) = false ∧
    (op == 0x58) = false ∧ (op == 0x5b) = false ∧ (op == 0xf3) = false ∧
    (op == 0xfd) = false ∧ (op == 0xfe) = false := by
  revert h op; decide

private theorem wfCodeAux_exact_len : ∀ (bs : List UInt8), wfCodeAux bs.length bs = true
  | [] => rfl
  | _ :: tl => wfCodeAux_exact_len tl

theorem pushOpcode_range_and_len {k : Nat} (h1 : 1 ≤ k) (h2 : k ≤ 32) :
    let opB : UInt8 := UInt8.ofNat (0x5f + k)
    (0x60 ≤ opB && opB ≤ 0x7f) = true ∧ (opB - 0x5f).toNat = k ∧
    Jaune.UInt8.toOpClass opB = .push ∧ opB.toNat - 95 = k := by
  match k, h1, h2 with
  | 1, _, _ | 2, _, _ | 3, _, _ | 4, _, _ | 5, _, _ | 6, _, _ | 7, _, _ | 8, _, _
  | 9, _, _ | 10, _, _ | 11, _, _ | 12, _, _ | 13, _, _ | 14, _, _ | 15, _, _ | 16, _, _
  | 17, _, _ | 18, _, _ | 19, _, _ | 20, _, _ | 21, _, _ | 22, _, _ | 23, _, _ | 24, _, _
  | 25, _, _ | 26, _, _ | 27, _, _ | 28, _, _ | 29, _, _ | 30, _, _ | 31, _, _ | 32, _, _ =>
    decide
  | 0, h, _ => exact absurd h (by decide)
  | n + 33, _, h => exact absurd h (by omega)

theorem encodePrimOp_wfCode {p : PrimOp} {hIn hOut : Nat}
    (hStep : primOpStepStack p hIn = .ok hOut) :
    wfCode (encodePrimOp p) = true := by
  cases p with
  | coreOp op =>
    dsimp only [primOpStepStack] at hStep
    cases hSpec : coreOpStackSpec op with
    | none => rw [hSpec] at hStep; cases hStep
    | some _ =>
      have hAllow : isAllowedCoreOp op = true := by unfold isAllowedCoreOp; simp [hSpec]
      have hNotPush := (isAllowedCoreOp_props hAllow).1
      unfold encodePrimOp wfCode wfCodeAux
      simp [hNotPush]; rfl
  | pushBytes bs =>
    unfold primOpStepStack at hStep
    by_cases hLen : (1 ≤ bs.length && bs.length ≤ 32) = true
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hLen
      obtain ⟨hRange, hSub, _, _⟩ := pushOpcode_range_and_len hLen.1 hLen.2
      unfold encodePrimOp wfCode wfCodeAux
      simp only [hRange, ↓reduceIte, hSub]
      exact wfCodeAux_exact_len bs
    · simp [hLen] at hStep

theorem encodeHaltOp_wfCode (hop : HaltOp) : wfCode (encodeHaltOp hop) = true := by
  cases hop <;> rfl

theorem emitStmt_length (fnOffsets : Array Nat) :
    ∀ (s : EvmStmt) (pc : Nat), (emitStmt fnOffsets s pc).length = stmtByteSize s
  | .skip, _ => rfl
  | .prim _, _ => rfl
  | .halt hop, _ => by cases hop <;> rfl
  | .seq s1 s2, pc => by
    simp only [emitStmt, List.length_append, emitStmt_length fnOffsets s1,
      emitStmt_length fnOffsets s2, stmtByteSize]
  | .ifNz t e, pc => by
    simp only [emitStmt, List.length_append, List.length_cons, List.length_nil,
      encodePush2_length, emitStmt_length fnOffsets t, emitStmt_length fnOffsets e, stmtByteSize]
    omega
  | .whileNz c b, pc => by
    simp only [emitStmt, List.length_append, List.length_cons, List.length_nil,
      encodePush2_length, emitStmt_length fnOffsets c, emitStmt_length fnOffsets b, stmtByteSize]
    omega
  | .callFn _, _ => rfl

theorem emitStmt_wfCode (fnOffsets : Array Nat) {fnBound : Nat} :
    ∀ (s : EvmStmt) (h : Nat) (out : Option Nat),
      checkStmtStack fnBound s h = .ok out →
      ∀ (pc : Nat), wfCode (emitStmt fnOffsets s pc) = true
  | .skip, _, _, _, _ => rfl
  | .prim p, h, _, hOk, _ => by
    unfold checkStmtStack at hOk
    cases hp : primOpStepStack p h with
    | error _ => rw [hp] at hOk; cases hOk
    | ok _ => exact encodePrimOp_wfCode hp
  | .halt hop, _, _, _, _ => encodeHaltOp_wfCode hop
  | .seq s1 s2, h, out, hOk, pc => by
    unfold checkStmtStack at hOk
    cases h1 : checkStmtStack fnBound s1 h with
    | error _ => rw [h1] at hOk; cases hOk
    | ok o1 =>
      rw [h1] at hOk; dsimp only [Bind.bind, Except.bind] at hOk
      cases o1 with
      | none => cases hOk
      | some hMid =>
        exact wfCode_append (emitStmt_wfCode fnOffsets s1 h _ h1 pc)
          (emitStmt_wfCode fnOffsets s2 hMid out hOk _)
  | .ifNz t e, h, _, hOk, pc => by
    unfold checkStmtStack at hOk
    by_cases hh : h < 1
    · simp [hh] at hOk
    · simp only [hh, ↓reduceIte] at hOk
      cases ht : checkStmtStack fnBound t (h - 1) with
      | error _ => rw [ht] at hOk; cases hOk
      | ok rt =>
        rw [ht] at hOk; dsimp only [Bind.bind, Except.bind] at hOk
        cases he : checkStmtStack fnBound e (h - 1) with
        | error _ => rw [he] at hOk; cases hOk
        | ok re =>
          unfold emitStmt; dsimp only; simp only [List.append_assoc]
          refine wfCode_append (rfl : wfCode [0x15] = true) ?_
          refine wfCode_append (encodePush2_wfCode _) ?_
          refine wfCode_append (rfl : wfCode [0x57] = true) ?_
          refine wfCode_append (emitStmt_wfCode fnOffsets t (h - 1) rt ht _) ?_
          refine wfCode_append (encodePush2_wfCode _) ?_
          refine wfCode_append (rfl : wfCode [0x56, 0x5b] = true) ?_
          exact wfCode_append (emitStmt_wfCode fnOffsets e (h - 1) re he _) rfl
  | .whileNz c b, h, _, hOk, pc => by
    unfold checkStmtStack at hOk
    cases hc : checkStmtStack fnBound c h with
    | error _ => rw [hc] at hOk; cases hOk
    | ok rc =>
      rw [hc] at hOk; dsimp only [Bind.bind, Except.bind] at hOk
      cases rc with
      | none => cases hOk
      | some hCond =>
        by_cases hNe : (hCond != h + 1) = true
        · simp [hNe] at hOk
        · simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hOk
          cases hb : checkStmtStack fnBound b h with
          | error _ => rw [hb] at hOk; cases hOk
          | ok rb =>
            unfold emitStmt; dsimp only; simp only [List.append_assoc]
            refine wfCode_append (rfl : wfCode [0x5b] = true) ?_
            refine wfCode_append (emitStmt_wfCode fnOffsets c h (some hCond) hc _) ?_
            refine wfCode_append (rfl : wfCode [0x15] = true) ?_
            refine wfCode_append (encodePush2_wfCode _) ?_
            refine wfCode_append (rfl : wfCode [0x57] = true) ?_
            refine wfCode_append (emitStmt_wfCode fnOffsets b h rb hb _) ?_
            exact wfCode_append (encodePush2_wfCode _) rfl
  | .callFn _, _, _, _, _ => by
    unfold emitStmt; dsimp only; simp only [List.append_assoc]
    refine wfCode_append (encodePush2_wfCode _) ?_
    exact wfCode_append (encodePush2_wfCode _) rfl

private theorem byteArray_getElem_of_toList {code : ByteArray} {pre suf : List UInt8} {b : UInt8}
    (hEq : code.data.toList = pre ++ (b :: suf)) (hk : pre.length < code.size) :
    code[pre.length]'hk = b := by
  rcases code with ⟨⟨lst⟩⟩
  change lst = pre ++ (b :: suf) at hEq
  simp only [ByteArray.getElem_eq_getElem_data]
  have h1 : (pre ++ (b :: suf))[pre.length]'(by simp) = b := by
    rw [List.getElem_append_right (Nat.le_refl _)]; simp
  simp [hEq]

private theorem wfCodeAux_split :
    ∀ (k : Nat) (rest : List UInt8),
      wfCodeAux k rest = true →
      ∃ imm tail, rest = imm ++ tail ∧ imm.length = k ∧ wfCode tail = true
  | 0, rest, h => ⟨[], rest, rfl, rfl, h⟩
  | k + 1, [], h => by simp [wfCodeAux] at h
  | k + 1, x :: xs, h => by
    obtain ⟨imm, tail, rfl, hi, ht⟩ := wfCodeAux_split k xs h
    exact ⟨x :: imm, tail, rfl, by simp [hi], ht⟩

private theorem noPushBefore_wfCode_transport (code : ByteArray) :
    ∀ (n : Nat) (pre a suf : List UInt8),
      a.length = n →
      code.data.toList = pre ++ a ++ suf →
      wfCode a = true →
      Jaune.noPushBefore code pre.length 32 = true →
      Jaune.noPushBefore code (pre.length + a.length) 32 = true := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro pre a suf hLen hEq hWf hNoPush
    cases a with
    | nil => simpa using hNoPush
    | cons b rest =>
      have hEq1 : code.data.toList = pre ++ (b :: (rest ++ suf)) := by
        rw [hEq]; simp [List.append_assoc]
      have hGet : ∀ hk : pre.length < code.size, code[pre.length]'hk = b :=
        byteArray_getElem_of_toList hEq1
      by_cases hPush : (0x60 ≤ b && b ≤ 0x7f) = true
      · have hRange : 96 ≤ b.toNat ∧ b.toNat ≤ 127 := by
          simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le] at hPush
          exact hPush
        let immLen := (b - 0x5f).toNat
        have hImmLen : immLen = b.toNat - 95 := by
          change (b - 0x5f).toNat = b.toNat - 95
          rw [UInt8.toNat_sub_of_le]
          · rfl
          · exact UInt8.le_iff_toNat_le.mpr (by change 95 ≤ b.toNat; omega)
        have hw : wfCodeAux immLen rest = true := by
          unfold wfCode wfCodeAux at hWf
          simpa [hPush, immLen] using hWf
        obtain ⟨imm, tail, rfl, himm, htail⟩ := wfCodeAux_split immLen rest hw
        have hStep := Jaune.noPushBefore_add (cd := code) (k := pre.length) (s := 1 + immLen)
          (fun hk => Or.inl ⟨by rw [hGet hk]; exact hRange.1, by rw [hGet hk]; exact hRange.2,
            by rw [hGet hk]; omega⟩) hNoPush
        have hPreLen : (pre ++ (b :: imm)).length = pre.length + (1 + immLen) := by
          simp [himm]; omega
        rw [← hPreLen] at hStep
        have hEq' : code.data.toList = (pre ++ (b :: imm)) ++ tail ++ suf := by
          rw [hEq]; simp [List.append_assoc]
        have hTailLt : tail.length < n := by
          rw [← hLen]; simp; omega
        have hDone := ih tail.length hTailLt (pre ++ (b :: imm)) tail suf rfl hEq' htail hStep
        have hLenEq : (pre ++ (b :: imm)).length + tail.length =
            pre.length + (b :: (imm ++ tail)).length := by
          simp [himm]; omega
        rwa [hLenEq] at hDone
      · have hNotRange : b.toNat < 96 ∨ 127 < b.toNat := by
          have hNeg : ¬ (96 ≤ b.toNat ∧ b.toNat ≤ 127) := by
            intro ⟨h1, h2⟩
            apply hPush
            simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le]
            exact ⟨h1, h2⟩
          omega
        have hTailWf : wfCode rest = true := by
          unfold wfCode wfCodeAux at hWf
          simp only [hPush, Bool.false_eq_true, ↓reduceIte] at hWf
          exact hWf
        have hStep := Jaune.noPushBefore_add (cd := code) (k := pre.length) (s := 1)
          (fun hk => Or.inr ⟨by rw [hGet hk]; exact hNotRange, rfl⟩) hNoPush
        have hPreLen : (pre ++ [b]).length = pre.length + 1 := by simp
        rw [← hPreLen] at hStep
        have hEq' : code.data.toList = (pre ++ [b]) ++ rest ++ suf := by
          rw [hEq]; simp [List.append_assoc]
        have hTailLt : rest.length < n := by rw [← hLen]; simp
        have hDone := ih rest.length hTailLt (pre ++ [b]) rest suf rfl hEq' hTailWf hStep
        have hLenEq : (pre ++ [b]).length + rest.length = pre.length + (b :: rest).length := by
          simp; omega
        rwa [hLenEq] at hDone

/-- Compositional code-slice & `Jaune.noPushBefore` witness at byte offset `basePc`. -/
structure CodeAt (code : ByteArray) (basePc : Nat) (frag : List UInt8) : Type where
  pre     : List UInt8
  suf     : List UInt8
  eqBytes : code.data.toList = pre ++ frag ++ suf
  preLen  : pre.length = basePc
  noPush  : Jaune.noPushBefore code basePc 32 = true
  wfFrag  : wfCode frag = true
  sizeCap : code.size ≤ maxCodeSize

def CodeAt.sub {code : ByteArray} {basePc : Nat} {a b c : List UInt8}
    (h : CodeAt code basePc (a ++ b ++ c))
    (hwa : wfCode a = true) (hwb : wfCode b = true) :
    CodeAt code (basePc + a.length) b where
  pre     := h.pre ++ a
  suf     := c ++ h.suf
  eqBytes := by rw [h.eqBytes]; simp [List.append_assoc]
  preLen  := by simp [h.preLen]
  noPush  := by
    have hEq : code.data.toList = h.pre ++ a ++ (b ++ c ++ h.suf) := by
      rw [h.eqBytes]; simp [List.append_assoc]
    have hTrans := noPushBefore_wfCode_transport code a.length h.pre a (b ++ c ++ h.suf)
      rfl hEq hwa (by rw [h.preLen]; exact h.noPush)
    rw [← h.preLen]
    exact hTrans
  wfFrag  := hwb
  sizeCap := h.sizeCap

theorem CodeAt.offset_lt_65536 {code : ByteArray} {basePc : Nat} {frag : List UInt8}
    (h : CodeAt code basePc frag) :
    basePc + frag.length < 65536 := by
  have hSz : code.data.toList.length ≤ maxCodeSize := by
    rcases code with ⟨⟨lst⟩⟩; exact h.sizeCap
  rw [h.eqBytes] at hSz
  simp only [List.length_append, h.preLen] at hSz
  unfold maxCodeSize at hSz
  omega

theorem CodeAt.basePc_lt_size {code : ByteArray} {basePc : Nat} {b : UInt8} {rest : List UInt8}
    (h : CodeAt code basePc (b :: rest)) : basePc < code.size := by
  rcases code with ⟨⟨lst⟩⟩
  change basePc < lst.length
  have hEq := h.eqBytes
  change lst = h.pre ++ (b :: rest) ++ h.suf at hEq
  rw [hEq]; simp [h.preLen]

private theorem getElem_congr_idx {code : ByteArray} {i j : Nat} (hij : i = j)
    (hi : i < code.size) (hj : j < code.size) : code[i]'hi = code[j]'hj := by
  subst hij; rfl

theorem CodeAt.getElem_head {code : ByteArray} {basePc : Nat} {b : UInt8} {rest : List UInt8}
    (h : CodeAt code basePc (b :: rest)) :
    code[basePc]'(h.basePc_lt_size) = b := by
  have hEq : code.data.toList = h.pre ++ (b :: (rest ++ h.suf)) := by
    rw [h.eqBytes]; simp [List.append_assoc]
  have hLt : h.pre.length < code.size := by rw [h.preLen]; exact h.basePc_lt_size
  rw [getElem_congr_idx h.preLen.symm h.basePc_lt_size hLt]
  exact byteArray_getElem_of_toList hEq hLt

theorem CodeAt.jumpable {code : ByteArray} {basePc : Nat} {rest : List UInt8}
    (h : CodeAt code basePc (0x5b :: rest)) :
    Jaune.jumpable code basePc = true := by
  unfold Jaune.jumpable
  rw [dite_eq_left h.basePc_lt_size, h.getElem_head]
  exact h.noPush

private theorem sliceD_of_toList {code : ByteArray} {p imm s : List UInt8}
    (hEq : code.data.toList = p ++ imm ++ s) :
    Jaune.ByteArray.sliceD code p.length imm.length 0 = imm := by
  induction imm generalizing p with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons, Jaune.ByteArray.sliceD]
    have hLt : p.length < code.size := by
      rcases code with ⟨⟨lst⟩⟩
      change lst = p ++ (x :: xs) ++ s at hEq
      change p.length < lst.length
      rw [hEq]; simp
    rw [dite_eq_left hLt]
    have hEq1 : code.data.toList = p ++ (x :: (xs ++ s)) := by
      rw [hEq]; simp [List.append_assoc]
    rw [byteArray_getElem_of_toList hEq1 hLt]
    congr 1
    have hEq' : code.data.toList = (p ++ [x]) ++ xs ++ s := by
      rw [hEq]; simp [List.append_assoc]
    have hLen' : (p ++ [x]).length = p.length + 1 := by simp
    rw [← hLen']
    exact ih hEq'

theorem CodeAt.sliceD_after_head {code : ByteArray} {basePc : Nat}
    {op : UInt8} {imm rest : List UInt8}
    (h : CodeAt code basePc (op :: (imm ++ rest))) :
    Jaune.ByteArray.sliceD code (basePc + 1) imm.length 0 = imm := by
  have hEq : code.data.toList = (h.pre ++ [op]) ++ imm ++ (rest ++ h.suf) := by
    rw [h.eqBytes]; simp [List.append_assoc]
  have hLen : (h.pre ++ [op]).length = basePc + 1 := by simp [h.preLen]
  rw [← hLen]
  exact sliceD_of_toList hEq

private theorem getOp_at_byte_plain {code : ByteArray} {pc : Nat} {b : UInt8}
    (hLt : pc < code.size) (hB : code[pc]'hLt = b) (hCls : Jaune.UInt8.toOpClass b = .plain)
    (hE6 : b ≠ 0xE6) (hE7 : b ≠ 0xE7) (hE8 : b ≠ 0xE8) :
    Jaune.ByteArray.getOp code pc = Jaune.UInt8.toPlainOp b <&> (.next ∘ .plain) := by
  unfold Jaune.ByteArray.getOp
  rw [dite_eq_left hLt]
  dsimp only
  split <;> rename_i h' <;> rw [hB, hCls] at h'
  · split
    · rename_i hE _; simp only [hB] at hE; exact absurd hE hE6
    · rename_i hE _; simp only [hB] at hE; exact absurd hE hE7
    · rename_i hE _; simp only [hB] at hE; exact absurd hE hE8
    · simp only [hB]
  · cases h'
  · cases h'
  · cases h'
  · cases h'

private theorem getOp_at_byte_message {code : ByteArray} {pc : Nat} {b : UInt8}
    (hLt : pc < code.size) (hB : code[pc]'hLt = b) (hCls : Jaune.UInt8.toOpClass b = .message) :
    Jaune.ByteArray.getOp code pc = Jaune.UInt8.toMessageOp b <&> (.next ∘ .message) := by
  unfold Jaune.ByteArray.getOp
  rw [dite_eq_left hLt]
  dsimp only
  split <;> rename_i h' <;> rw [hB, hCls] at h'
  · cases h'
  · simp only [hB]
  · cases h'
  · cases h'
  · cases h'

private theorem getOp_at_byte_jump {code : ByteArray} {pc : Nat} {b : UInt8}
    (hLt : pc < code.size) (hB : code[pc]'hLt = b) (hCls : Jaune.UInt8.toOpClass b = .jump) :
    Jaune.ByteArray.getOp code pc = Jaune.UInt8.toJumpOp b <&> .jump := by
  unfold Jaune.ByteArray.getOp
  rw [dite_eq_left hLt]
  dsimp only
  split <;> rename_i h' <;> rw [hB, hCls] at h'
  · cases h'
  · cases h'
  · simp only [hB]
  · cases h'
  · cases h'

private theorem getOp_at_byte_halt {code : ByteArray} {pc : Nat} {b : UInt8}
    (hLt : pc < code.size) (hB : code[pc]'hLt = b) (hCls : Jaune.UInt8.toOpClass b = .halt) :
    Jaune.ByteArray.getOp code pc = Jaune.UInt8.toHaltOp b <&> .halt := by
  unfold Jaune.ByteArray.getOp
  rw [dite_eq_left hLt]
  dsimp only
  split <;> rename_i h' <;> rw [hB, hCls] at h'
  · cases h'
  · cases h'
  · cases h'
  · simp only [hB]
  · cases h'

private theorem getOp_at_byte_push {code : ByteArray} {pc : Nat} {b : UInt8}
    (hLt : pc < code.size) (hB : code[pc]'hLt = b) (hCls : Jaune.UInt8.toOpClass b = .push) :
    Jaune.ByteArray.getOp code pc =
      some (.next (.push (Jaune.ByteArray.sliceD code (pc + 1) (b.toNat - 95) 0) (by
        simp only [Jaune.ByteArray.length_sliceD]
        have := Jaune.le_of_toOpClass_eq_push b hCls
        omega))) := by
  unfold Jaune.ByteArray.getOp
  rw [dite_eq_left hLt]
  dsimp only
  split <;> rename_i h' <;> rw [hB, hCls] at h'
  · cases h'
  · cases h'
  · cases h'
  · cases h'
  · simp only [hB]

theorem CodeAt.getOp_stop {code : ByteArray} {pc : Nat} {rest : List UInt8}
    (h : CodeAt code pc (0x00 :: rest)) :
    Jaune.ByteArray.getOp code pc = some (.halt .stop) := by
  rw [getOp_at_byte_halt h.basePc_lt_size h.getElem_head rfl]; rfl

theorem CodeAt.getOp_return {code : ByteArray} {pc : Nat} {rest : List UInt8}
    (h : CodeAt code pc (0xf3 :: rest)) :
    Jaune.ByteArray.getOp code pc = some (.halt .return_) := by
  rw [getOp_at_byte_halt h.basePc_lt_size h.getElem_head rfl]; rfl

theorem CodeAt.getOp_revert {code : ByteArray} {pc : Nat} {rest : List UInt8}
    (h : CodeAt code pc (0xfd :: rest)) :
    Jaune.ByteArray.getOp code pc = some (.halt .revert) := by
  rw [getOp_at_byte_halt h.basePc_lt_size h.getElem_head rfl]; rfl

theorem CodeAt.getOp_invalid {code : ByteArray} {pc : Nat} {rest : List UInt8}
    (h : CodeAt code pc (0xfe :: rest)) :
    Jaune.ByteArray.getOp code pc = none := by
  rw [getOp_at_byte_message h.basePc_lt_size h.getElem_head rfl]; rfl

theorem CodeAt.getOp_jumpdest {code : ByteArray} {pc : Nat} {rest : List UInt8}
    (h : CodeAt code pc (0x5b :: rest)) :
    Jaune.ByteArray.getOp code pc = some (.jump .jumpdest) := by
  rw [getOp_at_byte_jump h.basePc_lt_size h.getElem_head rfl]; rfl

theorem CodeAt.getOp_jump {code : ByteArray} {pc : Nat} {rest : List UInt8}
    (h : CodeAt code pc (0x56 :: rest)) :
    Jaune.ByteArray.getOp code pc = some (.jump .jump) := by
  rw [getOp_at_byte_jump h.basePc_lt_size h.getElem_head rfl]; rfl

theorem CodeAt.getOp_jumpi {code : ByteArray} {pc : Nat} {rest : List UInt8}
    (h : CodeAt code pc (0x57 :: rest)) :
    Jaune.ByteArray.getOp code pc = some (.jump .jumpi) := by
  rw [getOp_at_byte_jump h.basePc_lt_size h.getElem_head rfl]; rfl

theorem CodeAt.getOp_iszero {code : ByteArray} {pc : Nat} {rest : List UInt8}
    (h : CodeAt code pc (0x15 :: rest)) :
    Jaune.ByteArray.getOp code pc = some (.next (.plain .iszero)) := by
  rw [getOp_at_byte_plain h.basePc_lt_size h.getElem_head rfl (by decide) (by decide) (by decide)]; rfl

theorem CodeAt.getOp_push2 {code : ByteArray} {pc target : Nat} {rest : List UInt8}
    (h : CodeAt code pc (encodePush2 target ++ rest)) :
    Jaune.ByteArray.getOp code pc =
      some (.next (.push [UInt8.ofNat ((target / 256) % 256), UInt8.ofNat (target % 256)] (by simp))) := by
  have h' : CodeAt code pc (0x61 :: ([UInt8.ofNat ((target / 256) % 256), UInt8.ofNat (target % 256)] ++ rest)) := h
  rw [getOp_at_byte_push h'.basePc_lt_size h'.getElem_head rfl]
  have hSl : Jaune.ByteArray.sliceD code (pc + 1) 2 0 =
      [UInt8.ofNat ((target / 256) % 256), UInt8.ofNat (target % 256)] := h'.sliceD_after_head
  change some (Jaune.Op.next (.push (Jaune.ByteArray.sliceD code (pc + 1) 2 0) _)) = _
  simp only [hSl]

private theorem getOp_coreOp_decode (code : ByteArray) (pc : Nat) (op : UInt8) (n : Jaune.NextOp)
    (hLt : pc < code.size) (hB : code[pc]'hLt = op) (hDec : primOpToNextOp (.coreOp op) = some n) :
    Jaune.ByteArray.getOp code pc = some (.next n) ∧ n.size = 1 := by
  unfold primOpToNextOp at hDec
  by_cases h5f : op == 0x5f
  · have hop : op = 0x5f := beq_iff_eq.mp h5f
    subst hop
    simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hDec
    subst hDec
    rw [getOp_at_byte_push hLt hB rfl]
    exact ⟨rfl, rfl⟩
  · simp only [h5f, Bool.false_eq_true, ↓reduceIte] at hDec
    by_cases hAllow : isAllowedCoreOp op = true
    · simp only [hAllow, ↓reduceIte] at hDec
      cases hCls : Jaune.UInt8.toOpClass op with
      | plain =>
        rw [hCls] at hDec
        cases hPl : Jaune.UInt8.toPlainOp op with
        | none => rw [hPl] at hDec; cases hDec
        | some po =>
          rw [hPl] at hDec; simp only [Option.map_some, Option.some.injEq] at hDec; subst hDec
          have hNotE : op ≠ 0xE6 ∧ op ≠ 0xE7 ∧ op ≠ 0xE8 := by
            refine ⟨?_, ?_, ?_⟩ <;> (intro he; subst he; simp [isAllowedCoreOp, coreOpStackSpec] at hAllow)
          rw [getOp_at_byte_plain hLt hB hCls hNotE.1 hNotE.2.1 hNotE.2.2, hPl]
          exact ⟨rfl, rfl⟩
      | message =>
        rw [hCls] at hDec
        cases hMsg : Jaune.UInt8.toMessageOp op with
        | none => rw [hMsg] at hDec; cases hDec
        | some mo =>
          rw [hMsg] at hDec; simp only [Option.map_some, Option.some.injEq] at hDec; subst hDec
          rw [getOp_at_byte_message hLt hB hCls]
          exact ⟨by rw [hMsg]; rfl, rfl⟩
      | jump => rw [hCls] at hDec; cases hDec
      | halt => rw [hCls] at hDec; cases hDec
      | push => rw [hCls] at hDec; cases hDec
    · simp [hAllow] at hDec

theorem CodeAt.getOp_primOp {code : ByteArray} {pc : Nat} {p : PrimOp} {rest : List UInt8}
    {n : Jaune.NextOp} (hAt : CodeAt code pc (encodePrimOp p ++ rest))
    (hDec : primOpToNextOp p = some n) :
    Jaune.ByteArray.getOp code pc = some (.next n) ∧ n.size = (encodePrimOp p).length := by
  cases p with
  | coreOp op =>
    have hAt' : CodeAt code pc (op :: rest) := hAt
    exact getOp_coreOp_decode code pc op n hAt'.basePc_lt_size hAt'.getElem_head hDec
  | pushBytes bs =>
    by_cases hLen : 1 ≤ bs.length ∧ bs.length ≤ 32
    · dsimp only [primOpToNextOp] at hDec
      rw [dite_eq_left hLen] at hDec
      injection hDec with hDec
      subst hDec
      obtain ⟨_, _, hCls, hSub⟩ := pushOpcode_range_and_len hLen.1 hLen.2
      have hAt' : CodeAt code pc (UInt8.ofNat (0x5f + bs.length) :: (bs ++ rest)) := by
        simpa [encodePrimOp, List.cons_append] using hAt
      constructor
      · rw [getOp_at_byte_push hAt'.basePc_lt_size hAt'.getElem_head hCls]
        have hSl := hAt'.sliceD_after_head
        have hSl' : Jaune.ByteArray.sliceD code (pc + 1) ((UInt8.ofNat (0x5f + bs.length)).toNat - 95) 0 = bs := by
          rw [hSub]; exact hSl
        simp only [hSl']
      · simp [Jaune.NextOp.size, encodePrimOp]
    · simp only [primOpToNextOp, hLen, ↓reduceDIte] at hDec
      cases hDec

private theorem isAllowedCoreOp_primOpToNextOp_isSome :
    ∀ op : UInt8, isAllowedCoreOp op = true → (primOpToNextOp (.coreOp op)).isSome = true := by
  decide

theorem primOpStepStack_some_nextOp {p : PrimOp} {h hNext : Nat}
    (hStep : primOpStepStack p h = .ok hNext) :
    ∃ n : Jaune.NextOp, primOpToNextOp p = some n := by
  cases p with
  | coreOp op =>
    dsimp only [primOpStepStack] at hStep
    cases hSpec : coreOpStackSpec op with
    | none => rw [hSpec] at hStep; cases hStep
    | some _ =>
      have hAllow : isAllowedCoreOp op = true := by unfold isAllowedCoreOp; simp [hSpec]
      exact Option.isSome_iff_exists.mp (isAllowedCoreOp_primOpToNextOp_isSome op hAllow)
  | pushBytes bs =>
    dsimp only [primOpStepStack] at hStep
    by_cases hLen : (1 ≤ bs.length && bs.length ≤ 32) = true
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hLen
      exact ⟨.push bs hLen.2, by simp [primOpToNextOp, hLen.1, hLen.2]⟩
    · simp [hLen] at hStep

/-! ## 3. Gas-Measure Monotonicity (`evalStmt_gasMeasure_le`) -/

private theorem chargeGas_gasMeasure_eq {s s' : Jaune.Frame.State} {cost : Nat}
    (h : s.chargeGas cost = .ok s') :
    s'.machine.gasMeasure + cost = s.machine.gasMeasure := by
  unfold Jaune.Frame.State.chargeGas Jaune.Frame.State.liftMachine Jaune.Machine.chargeGas Jaune.safeSub at h
  by_cases hLe : cost ≤ s.machine.gasLeft
  · simp only [hLe, ↓reduceIte, Except.ok.injEq] at h
    subst h
    unfold Jaune.Machine.gasMeasure Jaune.Frame.State.withMachine
    dsimp only
    omega
  · simp only [hLe, ↓reduceIte] at h
    cases h

theorem stepGlueJumpdest_gasMeasure {s s' : Jaune.Frame.State}
    (h : stepGlueJumpdest s = .ok s') :
    s'.machine.gasMeasure + 1 = s.machine.gasMeasure := by
  unfold stepGlueJumpdest at h
  cases hc : s.chargeGas Jaune.Gas.jumpdest with
  | error _ => rw [hc] at h; cases h
  | ok t =>
    rw [hc] at h; injection h with ht; subst ht
    exact chargeGas_gasMeasure_eq hc

theorem stepGluePush2_gasMeasure {s s' : Jaune.Frame.State} {w : Jaune.U256}
    (h : stepGluePush2 s w = .ok s') : s'.machine.gasMeasure ≤ s.machine.gasMeasure := by
  unfold stepGluePush2 at h
  cases hc : s.chargeGas Jaune.Gas.veryLow with
  | error _ => rw [hc] at h; cases h
  | ok s1 =>
    rw [hc] at h; dsimp only at h
    have g1 := chargeGas_gasMeasure_eq hc
    cases hp : s1.push w with
    | error _ => rw [hp] at h; cases h
    | ok s2 =>
      rw [hp] at h; injection h with hs2; subst hs2
      simp only [Jaune.Frame.State.push, Jaune.Frame.State.liftMachine, Jaune.Machine.push] at hp
      by_cases hRoom : s1.machine.stack.length < 1024
      · simp only [hRoom, ↓reduceIte, Except.ok.injEq] at hp
        subst hp
        unfold Jaune.Frame.State.withMachine
        unfold Jaune.Machine.gasMeasure at g1 ⊢
        dsimp only
        omega
      · simp only [hRoom, ↓reduceIte] at hp
        cases hp

theorem stepGlueJump_gasMeasure {s s' : Jaune.Frame.State}
    (h : stepGlueJump s = .ok s') : s'.machine.gasMeasure ≤ s.machine.gasMeasure := by
  unfold stepGlueJump at h
  cases hp : s.pop with
  | error _ => rw [hp] at h; cases h
  | ok p1 =>
    rw [hp] at h; dsimp only at h
    unfold Jaune.Frame.State.pop Jaune.Frame.State.liftMachineValue Jaune.Machine.pop at hp
    cases hStk : s.machine.stack with
    | nil => rw [hStk] at hp; cases hp
    | cons _ rest =>
      rw [hStk] at hp; cases hp
      cases hc : (s.withMachine { s.machine with stack := rest }).chargeGas Jaune.Gas.mid with
      | error _ => rw [hc] at h; cases h
      | ok t =>
        rw [hc] at h; injection h with ht; subst ht
        have g1 := chargeGas_gasMeasure_eq hc
        unfold Jaune.Machine.gasMeasure Jaune.Frame.State.withMachine at *
        dsimp only at *
        omega

theorem stepGlueJumpi_gasMeasure {s s' : Jaune.Frame.State} {w : Jaune.U256}
    (h : stepGlueJumpi s = .ok (w, s')) : s'.machine.gasMeasure ≤ s.machine.gasMeasure := by
  unfold stepGlueJumpi at h
  cases hp1 : s.pop with
  | error _ => rw [hp1] at h; cases h
  | ok p1 =>
    rw [hp1] at h; dsimp only at h
    unfold Jaune.Frame.State.pop Jaune.Frame.State.liftMachineValue Jaune.Machine.pop at hp1
    cases hStk1 : s.machine.stack with
    | nil => rw [hStk1] at hp1; cases hp1
    | cons _ rest1 =>
      rw [hStk1] at hp1; cases hp1
      cases hp2 : (s.withMachine { s.machine with stack := rest1 }).pop with
      | error _ => rw [hp2] at h; cases h
      | ok p2 =>
        rw [hp2] at h; dsimp only at h
        unfold Jaune.Frame.State.pop Jaune.Frame.State.liftMachineValue Jaune.Machine.pop at hp2
        cases rest1 with
        | nil => simp [Jaune.Frame.State.withMachine] at hp2
        | cons cond rest2 =>
          simp only [Jaune.Frame.State.withMachine, Except.ok.injEq] at hp2
          subst hp2
          dsimp only at h
          generalize hs2 : ({ machine := { s.machine with stack := rest2 }, world := s.world, substate := s.substate, trail := s.trail } : Jaune.Frame.State) = s2
          have hs2Eq : s2.machine.gasMeasure = s.machine.gasMeasure := by rw [← hs2]; rfl
          rw [hs2] at h
          cases hc : s2.chargeGas Jaune.Gas.high with
          | error _ => rw [hc] at h; cases h
          | ok t =>
            rw [hc] at h; injection h with hEq; injection hEq with _ hEq; subst hEq
            have g1 := chargeGas_gasMeasure_eq hc
            omega

theorem stepGlueIszero_gasMeasure {ctx : Jaune.CallContext} {s s' : Jaune.Frame.State}
    (h : stepGlueIszero ctx s = .ok s') : s'.machine.gasMeasure ≤ s.machine.gasMeasure := by
  unfold stepGlueIszero at h
  cases hs : Jaune.PlainOp.stepCore 0 ctx s .iszero with
  | error _ => rw [hs] at h; cases h
  | ok t =>
    rw [hs] at h; dsimp only at h; injection h with ht; subst ht
    have hB := Jaune.NextOp.step_gasBound ⟨0, ctx, s⟩ (.plain .iszero)
    have hEq : Jaune.NextOp.step ⟨0, ctx, s⟩ (.plain .iszero) = .next 1 t := by
      simp [Jaune.NextOp.step, Jaune.PlainOp.step, hs, Jaune.Step.ofHalt, Jaune.NextOp.size]
    rw [hEq] at hB
    exact Nat.le_of_lt hB

theorem runNextOpJaune_gasMeasure_le {ctx : Jaune.CallContext} {s s' : Jaune.Frame.State}
    {n : Jaune.NextOp} (h : runNextOpJaune ctx s n = .cont s') :
    s'.machine.gasMeasure ≤ s.machine.gasMeasure := by
  unfold runNextOpJaune at h
  have hB := Jaune.NextOp.step_gasBound ⟨0, ctx, s⟩ n
  cases hs : Jaune.NextOp.step ⟨0, ctx, s⟩ n with
  | exit _ => rw [hs] at h; cases h
  | next _ t =>
    rw [hs] at h hB; dsimp only at h; injection h with ht; subst ht
    exact Nat.le_of_lt hB
  | spawn child pending pc =>
    rw [hs] at h hB
    dsimp only [Jaune.Step.GasBound] at hB h
    cases hEnt : Jaune.enter child with
    | done res =>
      rw [hEnt] at h; dsimp only at h
      cases hRes : res with
      | error _ => rw [hRes] at h; simp [Jaune.resumeCaller] at h
      | ok r =>
        rw [hRes] at h
        have hrLe : r.gasMeasure ≤ child.message.gas := Jaune.enter_done_gasLe (hEnt.trans (by rw [hRes]))
        unfold Jaune.resumeCaller at h; dsimp only at h
        cases hr : Jaune.resume ctx.block.rules pending child.checkpoint r with
        | error _ => rw [hr] at h; cases h
        | ok x =>
          rw [hr] at h
          cases x with
          | error _ => cases h
          | ok t =>
            dsimp only at h; injection h with ht; subst ht
            have hRg : t.machine.gasMeasure ≤ child.checkpoint.machine.gasMeasure + r.gasMeasure :=
              Jaune.resume_gasLe hr
            omega
    | run cr =>
      rw [hEnt] at h; dsimp only at h
      cases hSet : (Jaune.Frame.run cr >>= Jaune.settle child) with
      | error _ => rw [hSet] at h; simp [Jaune.resumeCaller] at h
      | ok r =>
        rw [hSet] at h
        have hrLe : r.gasMeasure ≤ child.message.gas := by
          have hEntGas := Jaune.enter_run_gasMeasure hEnt
          cases hRun : Jaune.Frame.run cr with
          | error _ => rw [hRun] at hSet; cases hSet
          | ok e =>
            rw [hRun] at hSet
            have ⟨hRunRel⟩ := (Jaune.Frame.run_iff cr (.ok e)).mpr hRun
            have hS : e.SettledGasLe cr.state.machine.gasMeasure :=
              Jaune.Frame.Run.settledGasLe hRunRel
            rw [hEntGas] at hS
            exact Jaune.settle_gasLe hS hSet
        unfold Jaune.resumeCaller at h; dsimp only at h
        cases hr : Jaune.resume ctx.block.rules pending child.checkpoint r with
        | error _ => rw [hr] at h; cases h
        | ok x =>
          rw [hr] at h
          cases x with
          | error _ => cases h
          | ok t =>
            dsimp only at h; injection h with ht; subst ht
            have hRg : t.machine.gasMeasure ≤ child.checkpoint.machine.gasMeasure + r.gasMeasure :=
              Jaune.resume_gasLe hr
            omega

@[simp] theorem padHiddenStack_gasMeasure (h : Nat) (s : Jaune.Frame.State) :
    (padHiddenStack h s).machine.gasMeasure = s.machine.gasMeasure := rfl
@[simp] theorem stripHiddenStack_gasMeasure (h : Nat) (s : Jaune.Frame.State) :
    (stripHiddenStack h s).machine.gasMeasure = s.machine.gasMeasure := rfl
@[simp] theorem setStateStack_gasMeasure (s : Jaune.Frame.State) (stk : List Jaune.U256) :
    (setStateStack s stk).machine.gasMeasure = s.machine.gasMeasure := rfl

theorem evalWhileLoop_gasMeasure_le (ctx : Jaune.CallContext)
    (evalCond evalBody : Jaune.Frame.State → StmtResult) (hidden : Nat)
    (hCond : ∀ s s', evalCond s = .cont s' → s'.machine.gasMeasure ≤ s.machine.gasMeasure)
    (hBody : ∀ s s', evalBody s = .cont s' → s'.machine.gasMeasure ≤ s.machine.gasMeasure) :
    ∀ (fuel : Nat) (s s' : Jaune.Frame.State),
      evalWhileLoop ctx evalCond evalBody hidden fuel s = .cont s' →
      s'.machine.gasMeasure ≤ s.machine.gasMeasure
  | 0, _, _, h => by cases h
  | fuel + 1, s, s', h => by
    unfold evalWhileLoop at h
    cases h1 : stepGlueJumpdest (padHiddenStack hidden s) with
    | error _ => rw [h1] at h; cases h
    | ok sJd =>
      rw [h1] at h; dsimp only at h; have g1 := stepGlueJumpdest_gasMeasure h1
      cases h2 : evalCond (stripHiddenStack hidden sJd) with
      | halt _ => rw [h2] at h; cases h
      | cont sCond =>
        rw [h2] at h; dsimp only at h; have g2 := hCond _ _ h2
        cases h3 : stepGlueIszero ctx (padHiddenStack hidden sCond) with
        | error _ => rw [h3] at h; cases h
        | ok sIz =>
          rw [h3] at h; dsimp only at h; have g3 := stepGlueIszero_gasMeasure h3
          cases h4 : stepGluePush2 sIz 0 with
          | error _ => rw [h4] at h; cases h
          | ok sP2 =>
            rw [h4] at h; dsimp only at h; have g4 := stepGluePush2_gasMeasure h4
            cases h5 : stepGlueJumpi sP2 with
            | error _ => rw [h5] at h; cases h
            | ok pair =>
              rcases pair with ⟨izCond, sJi⟩
              rw [h5] at h; dsimp only at h; have g5 := stepGlueJumpi_gasMeasure h5
              by_cases hz : izCond = 0
              · simp only [hz, ↓reduceIte] at h
                cases h6 : evalBody (stripHiddenStack hidden sJi) with
                | halt _ => rw [h6] at h; cases h
                | cont sAfter =>
                  rw [h6] at h; dsimp only at h; have g6 := hBody _ _ h6
                  cases h7 : stepGluePush2 (padHiddenStack hidden sAfter) 0 with
                  | error _ => rw [h7] at h; cases h
                  | ok sBp2 =>
                    rw [h7] at h; dsimp only at h; have g7 := stepGluePush2_gasMeasure h7
                    cases h8 : stepGlueJump sBp2 with
                    | error _ => rw [h8] at h; cases h
                    | ok sBack =>
                      rw [h8] at h; dsimp only at h; have g8 := stepGlueJump_gasMeasure h8
                      have gRec := evalWhileLoop_gasMeasure_le ctx evalCond evalBody hidden hCond hBody fuel _ _ h
                      simp only [padHiddenStack_gasMeasure, stripHiddenStack_gasMeasure] at *
                      omega
              · simp only [hz, ↓reduceIte] at h
                cases h6 : stepGlueJumpdest sJi with
                | error _ => rw [h6] at h; cases h
                | ok sEx =>
                  rw [h6] at h; cases h; have g6 := stepGlueJumpdest_gasMeasure h6
                  simp only [padHiddenStack_gasMeasure, stripHiddenStack_gasMeasure] at *
                  omega

theorem evalStmt_gasMeasure_le (fns : Array EvmFn) (ctx : Jaune.CallContext) :
    ∀ (rank : Nat) (stmt : EvmStmt) (hidden : Nat) (s s' : Jaune.Frame.State),
      evalStmt fns ctx rank stmt hidden s = .cont s' →
      s'.machine.gasMeasure ≤ s.machine.gasMeasure := by
  intro rank
  induction rank using Nat.strongRecOn with
  | ind rank ihRank =>
    intro stmt
    induction stmt with
    | skip => intro _ _ _ h; unfold evalStmt at h; cases h; exact Nat.le_refl _
    | prim p =>
      intro hidden s s' h
      unfold evalStmt evalPrimOp at h
      cases hp : primOpToNextOp p with
      | none => rw [hp] at h; cases h
      | some n =>
        rw [hp] at h; dsimp only at h
        cases hr : runNextOpJaune ctx (padHiddenStack hidden s) n with
        | halt _ => rw [hr] at h; cases h
        | cont t =>
          rw [hr] at h; cases h
          simpa only [padHiddenStack_gasMeasure, stripHiddenStack_gasMeasure] using runNextOpJaune_gasMeasure_le hr
    | halt _ => intro _ _ _ h; unfold evalStmt at h; cases h
    | seq s1 s2 ih1 ih2 =>
      intro hidden s s' h
      unfold evalStmt at h
      cases h1 : evalStmt fns ctx rank s1 hidden s with
      | halt _ => rw [h1] at h; cases h
      | cont sMid => rw [h1] at h; exact Nat.le_trans (ih2 hidden sMid s' h) (ih1 hidden s sMid h1)
    | ifNz t e iht ihe =>
      intro hidden s s' h
      unfold evalStmt at h
      cases h1 : stepGlueIszero ctx (padHiddenStack hidden s) with
      | error _ => rw [h1] at h; cases h
      | ok sIz =>
        rw [h1] at h; dsimp only at h; have g1 := stepGlueIszero_gasMeasure h1
        cases h2 : stepGluePush2 sIz 0 with
        | error _ => rw [h2] at h; cases h
        | ok sP2 =>
          rw [h2] at h; dsimp only at h; have g2 := stepGluePush2_gasMeasure h2
          cases h3 : stepGlueJumpi sP2 with
          | error _ => rw [h3] at h; cases h
          | ok pair =>
            rcases pair with ⟨izCond, sJi⟩
            rw [h3] at h; dsimp only at h; have g3 := stepGlueJumpi_gasMeasure h3
            by_cases hz : izCond = 0
            · simp only [hz, ↓reduceIte] at h
              cases ht : evalStmt fns ctx rank t hidden (stripHiddenStack hidden sJi) with
              | halt _ => rw [ht] at h; cases h
              | cont sThen =>
                rw [ht] at h; dsimp only at h; have gt := iht hidden _ _ ht
                cases h4 : stepGluePush2 (padHiddenStack hidden sThen) 0 with
                | error _ => rw [h4] at h; cases h
                | ok sJp2 =>
                  rw [h4] at h; dsimp only at h; have g4 := stepGluePush2_gasMeasure h4
                  cases h5 : stepGlueJump sJp2 with
                  | error _ => rw [h5] at h; cases h
                  | ok sJmp =>
                    rw [h5] at h; dsimp only at h; have g5 := stepGlueJump_gasMeasure h5
                    cases h6 : stepGlueJumpdest sJmp with
                    | error _ => rw [h6] at h; cases h
                    | ok sJoin =>
                      rw [h6] at h; cases h; have g6 := stepGlueJumpdest_gasMeasure h6
                      simp only [padHiddenStack_gasMeasure, stripHiddenStack_gasMeasure] at *
                      omega
            · simp only [hz, ↓reduceIte] at h
              cases h4 : stepGlueJumpdest sJi with
              | error _ => rw [h4] at h; cases h
              | ok sE0 =>
                rw [h4] at h; dsimp only at h; have g4 := stepGlueJumpdest_gasMeasure h4
                cases he : evalStmt fns ctx rank e hidden (stripHiddenStack hidden sE0) with
                | halt _ => rw [he] at h; cases h
                | cont sE1 =>
                  rw [he] at h; dsimp only at h; have ge := ihe hidden _ _ he
                  cases h5 : stepGlueJumpdest (padHiddenStack hidden sE1) with
                  | error _ => rw [h5] at h; cases h
                  | ok sJoin =>
                    rw [h5] at h; cases h; have g5 := stepGlueJumpdest_gasMeasure h5
                    simp only [padHiddenStack_gasMeasure, stripHiddenStack_gasMeasure] at *
                    omega
    | whileNz c b ihc ihb =>
      intro hidden s s' h
      unfold evalStmt at h
      exact evalWhileLoop_gasMeasure_le ctx _ _ hidden
        (fun a a' ha => ihc hidden a a' ha)
        (fun a a' ha => ihb hidden a a' ha)
        (s.machine.gasMeasure + 1) s s' h
    | callFn idx =>
      intro hidden s s' h
      unfold evalStmt at h; dsimp only at h
      cases rank with
      | zero => cases h
      | succ r =>
        by_cases hlt : idx < r + 1
        · simp only [hlt, ↓reduceIte] at h
          cases hfn : fns[idx]? with
          | none => rw [hfn] at h; cases h
          | some fn =>
            rw [hfn] at h; dsimp only at h
            cases h1 : stepGluePush2 (padHiddenStack hidden s) 0 with
            | error _ => rw [h1] at h; cases h
            | ok s1 =>
              rw [h1] at h; dsimp only at h; have g1 := stepGluePush2_gasMeasure h1
              cases h2 : stepGluePush2 s1 0 with
              | error _ => rw [h2] at h; cases h
              | ok s2 =>
                rw [h2] at h; dsimp only at h; have g2 := stepGluePush2_gasMeasure h2
                cases h3 : stepGlueJump s2 with
                | error _ => rw [h3] at h; cases h
                | ok s3 =>
                  rw [h3] at h; dsimp only at h; have g3 := stepGlueJump_gasMeasure h3
                  cases h4 : stepGlueJumpdest s3 with
                  | error _ => rw [h4] at h; cases h
                  | ok s4 =>
                    rw [h4] at h; dsimp only at h; have g4 := stepGlueJumpdest_gasMeasure h4
                    cases hb : evalStmt fns ctx idx fn.body (hidden + 1 + s.machine.stack.length) (setStateStack s4 []) with
                    | halt _ => rw [hb] at h; cases h
                    | cont sRet =>
                      rw [hb] at h; dsimp only at h; have gb := ihRank idx hlt fn.body _ _ _ hb
                      cases h5 : stepGlueJump (padHiddenStack (hidden + 1 + s.machine.stack.length) sRet) with
                      | error _ => rw [h5] at h; cases h
                      | ok s5 =>
                        rw [h5] at h; dsimp only at h; have g5 := stepGlueJump_gasMeasure h5
                        cases h6 : stepGlueJumpdest s5 with
                        | error _ => rw [h6] at h; cases h
                        | ok s6 =>
                          rw [h6] at h; cases h; have g6 := stepGlueJumpdest_gasMeasure h6
                          simp only [padHiddenStack_gasMeasure, setStateStack_gasMeasure] at *
                          omega
        · simp [hlt] at h

end Dreggference.Evm
