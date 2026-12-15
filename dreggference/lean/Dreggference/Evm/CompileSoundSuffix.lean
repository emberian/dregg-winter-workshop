-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.CompileSoundAux

/-!
# Stack-Suffix Parametricity Against `Jaune` (`Dreggference.Evm.CompileSoundSuffix`)

Proves that every allowed primitive opcode (across all 6 `Jaune.Family` instruction families plus
multi-frame `CALL` / `STATICCALL`), every terminal `HaltOp`, and every compiler control-flow glue
step is parametric in hidden operand-stack words beneath the statically verified local frame:
- `StateSuffixRel loc b₁ b₂ s₁ s₂` with `b₁.length = b₂.length` is preserved by `NextOp.step`,
  `Jaune.enter`, `Jaune.Frame.run`, `Jaune.settle`, `Jaune.resumeCaller`, and `HaltOp.step`.
- Every allowed `PlainOp` (`≠ .pc`) is also PC-independent (`PlainOp.stepCore pc₁ = stepCore pc₂`).
-/

namespace Dreggference.Evm

set_option autoImplicit false

/-! ## 1. Machine-Level Stack-Suffix Primitives -/

/-- Replace the operand stack inside a `Jaune.Machine`. -/
def setMachStack (m : Jaune.Machine) (stk : List Jaune.U256) : Jaune.Machine :=
  { m with stack := stk }

@[simp] theorem setMachStack_stack (m : Jaune.Machine) (stk : List Jaune.U256) :
    (setMachStack m stk).stack = stk := rfl

@[simp] theorem setMachStack_setMachStack (m : Jaune.Machine) (s₁ s₂ : List Jaune.U256) :
    setMachStack (setMachStack m s₁) s₂ = setMachStack m s₂ := rfl

@[simp] theorem setMachStack_self (m : Jaune.Machine) :
    setMachStack m m.stack = m := by
  rcases m with ⟨_, _, _, _, _⟩; rfl

@[simp] theorem withMachine_self (s : Jaune.Frame.State) :
    s.withMachine s.machine = s := by
  rcases s with ⟨_, _, _, _⟩; rfl

@[simp] theorem withMachine_setStateStack (s : Jaune.Frame.State) (stk : List Jaune.U256)
    (m : Jaune.Machine) :
    (setStateStack s stk).withMachine m = s.withMachine m := rfl

theorem withMachine_setMachStack (base : Jaune.Frame.State) (m : Jaune.Machine) (stk : List Jaune.U256) :
    base.withMachine (setMachStack m stk) = setStateStack (base.withMachine m) stk := rfl

@[simp] theorem withMachine_setStateStack_mach (base : Jaune.Frame.State) (stk stk' : List Jaune.U256) :
    (setStateStack base stk).withMachine (setMachStack base.machine stk') = setStateStack base stk' := by
  rcases base with ⟨⟨_, _, _, _, _⟩, _, _, _⟩; rfl

@[simp] theorem setMachStack_memory (m : Jaune.Machine) (stk : List Jaune.U256) :
    (setMachStack m stk).memory = m.memory := rfl

@[simp] theorem setMachStack_returnData (m : Jaune.Machine) (stk : List Jaune.U256) :
    (setMachStack m stk).returnData = m.returnData := rfl

@[simp] theorem setMachStack_gasLeft (m : Jaune.Machine) (stk : List Jaune.U256) :
    (setMachStack m stk).gasLeft = m.gasLeft := rfl

@[simp] theorem setStateStack_machine (base : Jaune.Frame.State) (stk : List Jaune.U256) :
    (setStateStack base stk).machine = setMachStack base.machine stk := rfl

@[simp] theorem setStateStack_memoryExpansionCost (base : Jaune.Frame.State) (stk : List Jaune.U256)
    (ps : List (Nat × Nat)) :
    (setStateStack base stk).memoryExpansionCost ps = base.memoryExpansionCost ps := rfl

@[simp] theorem setStateStack_accessedAddresses (base : Jaune.Frame.State) (stk : List Jaune.U256) :
    (setStateStack base stk).accessedAddresses = base.accessedAddresses := rfl

@[simp] theorem setStateStack_gasLeft (base : Jaune.Frame.State) (stk : List Jaune.U256) :
    (setStateStack base stk).gasLeft = base.gasLeft := rfl

@[simp] theorem setStateStack_account (base : Jaune.Frame.State) (stk : List Jaune.U256) (a : Jaune.Address) :
    (setStateStack base stk).account a = base.account a := rfl

@[simp] theorem setStateStack_code (base : Jaune.Frame.State) (stk : List Jaune.U256) (a : Jaune.Address) :
    (setStateStack base stk).code a = base.code a := rfl

@[simp] theorem addAccessedAddress_setStateStack (base : Jaune.Frame.State) (stk : List Jaune.U256) (a : Jaune.Address) :
    (setStateStack base stk).addAccessedAddress a = setStateStack (base.addAccessedAddress a) stk := rfl

@[simp] theorem recordAccountRead_setStateStack (rules : Jaune.ForkRules) (base : Jaune.Frame.State)
    (stk : List Jaune.U256) (a : Jaune.Address) :
    (setStateStack base stk).recordAccountRead rules a = setStateStack (base.recordAccountRead rules a) stk := rfl

@[simp] theorem extendMemoryForAccesses_setStateStack (base : Jaune.Frame.State) (stk : List Jaune.U256)
    (ps : List (Nat × Nat)) :
    (setStateStack base stk).extendMemoryForAccesses ps = setStateStack (base.extendMemoryForAccesses ps) stk := rfl

@[simp] theorem drainStateGasReservoir_setStateStack (base : Jaune.Frame.State) (stk : List Jaune.U256) :
    (setStateStack base stk).drainStateGasReservoir =
      (base.drainStateGasReservoir.1, setStateStack base.drainStateGasReservoir.2 stk) := by
  rcases base with ⟨⟨_, _, _, _, _⟩, _, _, _⟩; rfl

@[simp] theorem delegationCost_setStateStack (rules : Jaune.ForkRules) (s : Jaune.Frame.State)
    (stk : List Jaune.U256) (addr : Jaune.Address) :
    Jaune.ForkRules.delegationCost rules (setStateStack s stk) addr =
      Jaune.ForkRules.delegationCost rules s addr := by
  unfold Jaune.ForkRules.delegationCost Jaune.GasSchedule.delegationCost
  by_cases h : rules.delegationEnabled = true
  · simp only [h, ↓reduceIte, setStateStack_code, setStateStack_accessedAddresses]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]

@[simp] theorem gasLeft_addAccessedAddress (s : Jaune.Frame.State) (a : Jaune.Address) :
    (s.addAccessedAddress a).gasLeft = s.gasLeft := rfl

@[simp] theorem gasLeft_recordAccountRead (rules : Jaune.ForkRules) (s : Jaune.Frame.State) (a : Jaune.Address) :
    (s.recordAccountRead rules a).gasLeft = s.gasLeft := rfl

@[simp] theorem state_pop_setStateStack (base : Jaune.Frame.State) (x : Jaune.U256) (rest : List Jaune.U256) :
    (setStateStack base (x :: rest)).pop = .ok (x, setStateStack base rest) := by
  rcases base with ⟨⟨_, _, _, _, _⟩, _, _, _⟩; rfl

@[simp] theorem state_popToNat_setStateStack (base : Jaune.Frame.State) (x : Jaune.U256) (rest : List Jaune.U256) :
    (setStateStack base (x :: rest)).popToNat = .ok (x.toNat, setStateStack base rest) := by
  rcases base with ⟨⟨_, _, _, _, _⟩, _, _, _⟩; rfl

@[simp] theorem state_popToAddress_setStateStack (base : Jaune.Frame.State) (x : Jaune.U256) (rest : List Jaune.U256) :
    (setStateStack base (x :: rest)).popToAddress = .ok (x.toAddress, setStateStack base rest) := by
  rcases base with ⟨⟨_, _, _, _, _⟩, _, _, _⟩; rfl

@[simp] theorem pop_setMachStack (m : Jaune.Machine) (x : Jaune.U256) (rest : List Jaune.U256) :
    (setMachStack m (x :: rest)).pop = .ok (x, setMachStack m rest) := rfl

@[simp] theorem popToNat_setMachStack (m : Jaune.Machine) (x : Jaune.U256) (rest : List Jaune.U256) :
    (setMachStack m (x :: rest)).popToNat = .ok (x.toNat, setMachStack m rest) := rfl

@[simp] theorem popToAddress_setMachStack (m : Jaune.Machine) (x : Jaune.U256) (rest : List Jaune.U256) :
    (setMachStack m (x :: rest)).popToAddress = .ok (x.toAddress, setMachStack m rest) := rfl

theorem popWords_exists_suffix (m : Jaune.Machine) :
    ∀ (arity : Fin 4) (loc : List Jaune.U256), arity.val ≤ loc.length →
      ∃ (args : Jaune.Words arity) (loc' : List Jaune.U256),
        loc'.length + arity.val = loc.length ∧
        ∀ b, (setMachStack m (loc ++ b)).popWords arity = .ok (args, setMachStack m (loc' ++ b))
  | ⟨0, _⟩, loc, _ => ⟨(), loc, Nat.add_zero _, fun _ => rfl⟩
  | ⟨1, _⟩, loc, h => by
    cases loc with
    | nil => simp at h
    | cons x xs => exact ⟨x, xs, by simp, fun _ => rfl⟩
  | ⟨2, _⟩, loc, h => by
    cases loc with
    | nil => simp at h
    | cons x rest =>
      cases rest with
      | nil => simp at h
      | cons y xs => exact ⟨(x, y), xs, by simp, fun _ => rfl⟩
  | ⟨3, _⟩, loc, h => by
    cases loc with
    | nil => simp at h
    | cons x rest =>
      cases rest with
      | nil => simp at h
      | cons y rest2 =>
        cases rest2 with
        | nil => simp at h
        | cons z xs => exact ⟨(x, y, z), xs, by simp, fun _ => rfl⟩

theorem popList_exists_suffix (m : Jaune.Machine) :
    ∀ (n : Nat) (loc : List Jaune.U256), n ≤ loc.length →
      ∃ (xs loc' : List Jaune.U256),
        loc'.length + n = loc.length ∧
        ∀ b, (setMachStack m (loc ++ b)).popList n = .ok (xs, setMachStack m (loc' ++ b))
  | 0, loc, _ => ⟨[], loc, Nat.add_zero _, fun _ => rfl⟩
  | n + 1, loc, h => by
    cases loc with
    | nil => simp at h
    | cons x rest =>
      have hRest : n ≤ rest.length := by simp at h; omega
      obtain ⟨ys, loc', hLen, hPop⟩ := popList_exists_suffix m n rest hRest
      refine ⟨x :: ys, loc', by simp; omega, fun b => ?_⟩
      unfold Jaune.Machine.popList
      simp only [List.cons_append, pop_setMachStack, hPop b]

theorem chargeGas_setMachStack (m : Jaune.Machine) (cost : Nat) (stk : List Jaune.U256) :
    (setMachStack m stk).chargeGas cost =
      match m.chargeGas cost with
      | .error (r, m') => .error (r, setMachStack m' stk)
      | .ok m' => .ok (setMachStack m' stk) := by
  rcases m with ⟨_, _, g, _, _⟩
  unfold setMachStack Jaune.Machine.chargeGas
  dsimp only
  cases Jaune.safeSub g cost <;> rfl

theorem chargeStateGas_setMachStack (m : Jaune.Machine) (amt : Nat) (stk : List Jaune.U256) :
    (setMachStack m stk).chargeStateGas amt =
      match m.chargeStateGas amt with
      | .error (r, m') => .error (r, setMachStack m' stk)
      | .ok m' => .ok (setMachStack m' stk) := by
  rcases m with ⟨_, _, g, sg, _⟩
  unfold setMachStack Jaune.Machine.chargeStateGas
  dsimp only
  by_cases h1 : amt ≤ sg.left
  · simp [h1]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : amt - sg.left ≤ g
    · simp [h2]
    · simp [h2]

theorem readMemory_setMachStack (m : Jaune.Machine) (off sz : Nat) (stk : List Jaune.U256) :
    (setMachStack m stk).readMemory off sz =
      let (bs, m') := m.readMemory off sz
      (bs, setMachStack m' stk) := by
  rcases m with ⟨_, _, _, _, _⟩; rfl

theorem writeMemory_setMachStack (m : Jaune.Machine) (off : Nat) (bs : Jaune.Bytes)
    (stk : List Jaune.U256) :
    (setMachStack m stk).writeMemory off bs = setMachStack (m.writeMemory off bs) stk := by
  rcases m with ⟨_, _, _, _, _⟩; rfl

theorem memoryExpansionCost_setMachStack (m : Jaune.Machine) (ps : List (Nat × Nat))
    (stk : List Jaune.U256) :
    (setMachStack m stk).memoryExpansionCost ps = m.memoryExpansionCost ps := rfl

theorem push_suffix_rel (m : Jaune.Machine) (w : Jaune.U256)
    (loc b₁ b₂ : List Jaune.U256) (hEq : b₁.length = b₂.length) :
    match (setMachStack m (loc ++ b₁)).push w, (setMachStack m (loc ++ b₂)).push w with
    | .error (r₁, m₁), .error (r₂, m₂) =>
        r₁ = r₂ ∧ m₁ = setMachStack m (loc ++ b₁) ∧ m₂ = setMachStack m (loc ++ b₂)
    | .ok m₁, .ok m₂ =>
        m₁ = setMachStack m ((w :: loc) ++ b₁) ∧ m₂ = setMachStack m ((w :: loc) ++ b₂)
    | _, _ => False := by
  rcases m with ⟨_, _, _, _, _⟩
  unfold Jaune.Machine.push setMachStack
  simp only [List.length_append, hEq]
  by_cases hRoom : loc.length + b₂.length < 1024
  · simp only [hRoom, ↓reduceIte, List.cons_append]; trivial
  · simp only [hRoom, ↓reduceIte]; trivial

private theorem list_set_append_left {α : Type} (xs ys : List α) (k : Nat) (v : α)
    (hk : k < xs.length) : (xs ++ ys).set k v = xs.set k v ++ ys := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons x rest ih =>
    cases k with
    | zero => rfl
    | succ k' =>
      simp only [List.cons_append, List.set_cons_succ]
      congr 1
      exact ih k' (by simp at hk; omega)

theorem list_swap_append_left (loc : List Jaune.U256) (k : Nat) (hk : k + 1 < loc.length) :
    ∃ loc' : List Jaune.U256, loc'.length = loc.length ∧
      ∀ b, Jaune.List.swap (loc ++ b) k = some (loc' ++ b) := by
  cases loc with
  | nil => simp at hk
  | cons x xs =>
    have hk' : k < xs.length := by simp at hk; omega
    cases hGet : xs[k]? with
    | none =>
      have := List.getElem?_eq_none_iff.mp hGet
      omega
    | some y =>
      refine ⟨y :: xs.set k x, by simp, fun b => ?_⟩
      unfold Jaune.List.swap
      simp only [List.cons_append, List.getElem?_append_left hk', hGet,
        list_set_append_left xs b k x hk']
      rfl

/-! ## 2. Frame-State `StateSuffixRel` Outcome & Per-Family Theorems -/

/-- Outcome relation for a local `Frame.State` step returning `Except (ExceptionalHalt × State) State`. -/
def HaltStepSuffixRel (hNext : Nat) (b₁ b₂ : List Jaune.U256)
    (r₁ r₂ : Except (Jaune.ExceptionalHalt × Jaune.Frame.State) Jaune.Frame.State) : Prop :=
  match r₁, r₂ with
  | .error (e₁, s₁), .error (e₂, s₂) => e₁ = e₂ ∧ StateObsEq s₁ s₂
  | .ok s₁, .ok s₂ => ∃ loc', loc'.length = hNext ∧ StateSuffixRel loc' b₁ b₂ s₁ s₂
  | _, _ => False

/-- Machine-level suffix outcome relation lifted via `Frame.State.liftMachine`. -/
def MachStepSuffixRel (hNext : Nat) (b₁ b₂ : List Jaune.U256)
    (r₁ r₂ : Except (Jaune.ExceptionalHalt × Jaune.Machine) Jaune.Machine) : Prop :=
  match r₁, r₂ with
  | .error (e₁, m₁), .error (e₂, m₂) =>
      e₁ = e₂ ∧ ∃ m0 stk₁ stk₂, m₁ = setMachStack m0 stk₁ ∧ m₂ = setMachStack m0 stk₂
  | .ok m₁, .ok m₂ =>
      ∃ m0 loc', loc'.length = hNext ∧
        m₁ = setMachStack m0 (loc' ++ b₁) ∧ m₂ = setMachStack m0 (loc' ++ b₂)
  | _, _ => False

theorem liftMachine_suffix (base : Jaune.Frame.State) {hNext : Nat} {loc b₁ b₂ : List Jaune.U256}
    {f : Jaune.Machine → Except (Jaune.ExceptionalHalt × Jaune.Machine) Jaune.Machine}
    (h : MachStepSuffixRel hNext b₁ b₂
      (f (setMachStack base.machine (loc ++ b₁)))
      (f (setMachStack base.machine (loc ++ b₂)))) :
    HaltStepSuffixRel hNext b₁ b₂
      ((setStateStack base (loc ++ b₁)).liftMachine f)
      ((setStateStack base (loc ++ b₂)).liftMachine f) := by
  unfold Jaune.Frame.State.liftMachine
  dsimp only [setStateStack_machine]
  cases hr1 : f (setMachStack base.machine (loc ++ b₁)) with
  | error e₁ =>
    rcases e₁ with ⟨h₁, m₁⟩
    cases hr2 : f (setMachStack base.machine (loc ++ b₂)) with
    | ok _ => rw [hr1, hr2] at h; exact False.elim h
    | error e₂ =>
      rcases e₂ with ⟨h₂, m₂⟩
      rw [hr1, hr2] at h
      rcases h with ⟨rfl, m0, stk₁, stk₂, rfl, rfl⟩
      exact ⟨rfl, StateObsEq.of_setStateStack (base.withMachine m0) stk₁ stk₂⟩
  | ok m₁ =>
    cases hr2 : f (setMachStack base.machine (loc ++ b₂)) with
    | error _ => rw [hr1, hr2] at h; exact False.elim h
    | ok m₂ =>
      rw [hr1, hr2] at h
      rcases h with ⟨m0, loc', hLen, rfl, rfl⟩
      exact ⟨loc', hLen, base.withMachine m0, rfl, rfl⟩

/-- `WordRow.step` preserves `MachStepSuffixRel`. -/
theorem wordRow_step_suffix (row : Jaune.WordRow) (opcodes : Jaune.OpcodeRules)
    (env : Jaune.Word.Env) (m : Jaune.Machine) (loc b₁ b₂ : List Jaune.U256)
    (hArity : row.arity.val ≤ loc.length) (hEq : b₁.length = b₂.length) :
    MachStepSuffixRel (loc.length - row.arity.val + if row.result.isSome then 1 else 0) b₁ b₂
      (row.step opcodes env (setMachStack m (loc ++ b₁)))
      (row.step opcodes env (setMachStack m (loc ++ b₂))) := by
  unfold Jaune.WordRow.step
  by_cases hAvail : row.available opcodes = true
  · simp only [hAvail, ↓reduceIte, bind, Except.bind, pure, Except.pure]
    obtain ⟨args, loc', hLen, hPop⟩ := popWords_exists_suffix m row.arity loc hArity
    rw [hPop b₁, hPop b₂]
    dsimp only
    rw [chargeGas_setMachStack, chargeGas_setMachStack]
    cases m.chargeGas (row.cost args) with
    | error e =>
      rcases e with ⟨r, m'⟩
      exact ⟨rfl, m', loc' ++ b₁, loc' ++ b₂, rfl, rfl⟩
    | ok m' =>
      cases hRes : row.result with
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, MachStepSuffixRel]
        exact ⟨m', loc', by omega, rfl, rfl⟩
      | some f =>
        simp only [Option.isSome_some, ↓reduceIte, setMachStack_memory,
          setMachStack_returnData, setMachStack_gasLeft]
        have hP := push_suffix_rel m' (f args ⟨env, m'.memory.size, m'.returnData, m'.gasLeft⟩) loc' b₁ b₂ hEq
        cases hp1 : (setMachStack m' (loc' ++ b₁)).push (f args ⟨env, m'.memory.size, m'.returnData, m'.gasLeft⟩) with
        | error e₁ =>
          rcases e₁ with ⟨r₁, m₁⟩
          cases hp2 : (setMachStack m' (loc' ++ b₂)).push (f args ⟨env, m'.memory.size, m'.returnData, m'.gasLeft⟩) with
          | ok _ => rw [hp1, hp2] at hP; exact False.elim hP
          | error e₂ =>
            rcases e₂ with ⟨r₂, m₂⟩
            rw [hp1, hp2] at hP; rcases hP with ⟨rfl, rfl, rfl⟩
            exact ⟨rfl, m', loc' ++ b₁, loc' ++ b₂, rfl, rfl⟩
        | ok m₁ =>
          cases hp2 : (setMachStack m' (loc' ++ b₂)).push (f args ⟨env, m'.memory.size, m'.returnData, m'.gasLeft⟩) with
          | error _ => rw [hp1, hp2] at hP; exact False.elim hP
          | ok m₂ =>
            rw [hp1, hp2] at hP; rcases hP with ⟨rfl, rfl⟩
            exact ⟨m', (f args ⟨env, m'.memory.size, m'.returnData, m'.gasLeft⟩) :: loc', by simp; omega, rfl, rfl⟩
  · simp only [hAvail, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
    exact ⟨rfl, m, loc ++ b₁, loc ++ b₂, rfl, rfl⟩

/-- `ShuffleRow.step` for `DUP k` preserves `MachStepSuffixRel`. -/
theorem shuffleRow_dup_suffix (row : Jaune.ShuffleRow) (k : Nat)
    (hSh : row.shuffle = some (.dup k)) (opcodes : Jaune.OpcodeRules)
    (m : Jaune.Machine) (loc b₁ b₂ : List Jaune.U256)
    (hk : k < loc.length) (hEq : b₁.length = b₂.length) :
    MachStepSuffixRel (loc.length + 1) b₁ b₂
      (row.step opcodes (setMachStack m (loc ++ b₁)))
      (row.step opcodes (setMachStack m (loc ++ b₂))) := by
  unfold Jaune.ShuffleRow.step
  by_cases hAvail : row.available opcodes = true
  · simp only [hAvail, ↓reduceIte, bind, Except.bind, hSh]
    rw [chargeGas_setMachStack, chargeGas_setMachStack]
    cases m.chargeGas row.cost with
    | error e =>
      rcases e with ⟨r, m'⟩
      exact ⟨rfl, m', loc ++ b₁, loc ++ b₂, rfl, rfl⟩
    | ok m' =>
      dsimp only [Jaune.Shuffle.step]
      simp only [setMachStack_stack, List.getElem?_append_left hk]
      cases hGet : loc[k]? with
      | none =>
        have := List.getElem?_eq_none_iff.mp hGet
        omega
      | some w =>
        dsimp only
        have hP := push_suffix_rel m' w loc b₁ b₂ hEq
        cases hp1 : (setMachStack m' (loc ++ b₁)).push w with
        | error e₁ =>
          rcases e₁ with ⟨r₁, m₁⟩
          cases hp2 : (setMachStack m' (loc ++ b₂)).push w with
          | ok _ => rw [hp1, hp2] at hP; exact False.elim hP
          | error e₂ =>
            rcases e₂ with ⟨r₂, m₂⟩
            rw [hp1, hp2] at hP; rcases hP with ⟨rfl, rfl, rfl⟩
            dsimp only [MachStepSuffixRel]
            exact ⟨rfl, m', loc ++ b₁, loc ++ b₂, rfl, rfl⟩
        | ok m₁ =>
          cases hp2 : (setMachStack m' (loc ++ b₂)).push w with
          | error _ => rw [hp1, hp2] at hP; exact False.elim hP
          | ok m₂ =>
            rw [hp1, hp2] at hP; rcases hP with ⟨rfl, rfl⟩
            dsimp only [MachStepSuffixRel]
            exact ⟨m', w :: loc, by simp, rfl, rfl⟩
  · simp only [hAvail, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
    exact ⟨rfl, m, loc ++ b₁, loc ++ b₂, rfl, rfl⟩

/-- `ShuffleRow.step` for `SWAP k` preserves `MachStepSuffixRel`. -/
theorem shuffleRow_swap_suffix (row : Jaune.ShuffleRow) (k : Nat)
    (hSh : row.shuffle = some (.swap k)) (opcodes : Jaune.OpcodeRules)
    (m : Jaune.Machine) (loc b₁ b₂ : List Jaune.U256)
    (hk : k + 1 < loc.length) :
    MachStepSuffixRel loc.length b₁ b₂
      (row.step opcodes (setMachStack m (loc ++ b₁)))
      (row.step opcodes (setMachStack m (loc ++ b₂))) := by
  unfold Jaune.ShuffleRow.step
  by_cases hAvail : row.available opcodes = true
  · simp only [hAvail, ↓reduceIte, bind, Except.bind, hSh]
    rw [chargeGas_setMachStack, chargeGas_setMachStack]
    cases m.chargeGas row.cost with
    | error e =>
      rcases e with ⟨r, m'⟩
      exact ⟨rfl, m', loc ++ b₁, loc ++ b₂, rfl, rfl⟩
    | ok m' =>
      dsimp only [Jaune.Shuffle.step]
      obtain ⟨loc', hLen, hSw⟩ := list_swap_append_left loc k hk
      simp only [setMachStack_stack, hSw]
      exact ⟨m', loc', hLen, rfl, rfl⟩
  · simp only [hAvail, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
    exact ⟨rfl, m, loc ++ b₁, loc ++ b₂, rfl, rfl⟩

/-- Number of words pushed by a `Jaune.MemoryEffect`. -/
def memoryEffectPushes : {a : Fin 4} → Jaune.MemoryEffect a → Nat
  | _, .load => 1
  | _, .digest => 1
  | _, _ => 0

private theorem memoryEffect_apply_pushCount :
    ∀ {a : Fin 4} (eff : Jaune.MemoryEffect a)
      (cd : Jaune.Bytes) (code : ByteArray) (rd : Jaune.Bytes) (args : Jaune.Words a)
      (mem mem' : Jaune.Memory) (res : Option Jaune.U256),
      eff.apply cd code rd args mem = some (mem', res) →
      (if res.isSome then 1 else 0) = memoryEffectPushes eff
  | _, .copy .calldata, _, _, _, _, _, _, _, h => by
    unfold Jaune.MemoryEffect.apply at h; injection h with h1; injection h1 with _ h2; subst h2; rfl
  | _, .copy .code, _, _, _, _, _, _, _, h => by
    unfold Jaune.MemoryEffect.apply at h; injection h with h1; injection h1 with _ h2; subst h2; rfl
  | _, .copy .returnData, _, _, rd, (_, o, n), _, _, _, h => by
    unfold Jaune.MemoryEffect.apply at h
    by_cases hRd : rd.length < o.toNat + n.toNat
    · simp only [hRd, ↓reduceIte] at h; cases h
    · simp only [hRd, ↓reduceIte] at h
      injection h with h1; injection h1 with _ h2; subst h2; rfl
  | _, .move, _, _, _, (_, s, n), mem, _, _, h => by
    unfold Jaune.MemoryEffect.apply at h
    rcases mem.read s.toNat n.toNat with ⟨_, _⟩
    dsimp only at h; injection h with h1; injection h1 with _ h2; subst h2; rfl
  | _, .storeWord, _, _, _, _, _, _, _, h => by
    unfold Jaune.MemoryEffect.apply at h; injection h with h1; injection h1 with _ h2; subst h2; rfl
  | _, .storeByte, _, _, _, _, _, _, _, h => by
    unfold Jaune.MemoryEffect.apply at h; injection h with h1; injection h1 with _ h2; subst h2; rfl
  | _, .load, _, _, _, i, mem, _, _, h => by
    unfold Jaune.MemoryEffect.apply at h
    rcases mem.read i.toNat 32 with ⟨_, _⟩
    dsimp only at h; injection h with h1; injection h1 with _ h2; subst h2; rfl
  | _, .digest, _, _, _, _, _, _, _, h => by
    unfold Jaune.MemoryEffect.apply at h; injection h with h1; injection h1 with _ h2; subst h2; rfl

/-- `MemoryRow.step` preserves `MachStepSuffixRel`. -/
theorem memoryRow_step_suffix (row : Jaune.MemoryRow) (opcodes : Jaune.OpcodeRules)
    (ctx : Jaune.CallContext) (m : Jaune.Machine) (loc b₁ b₂ : List Jaune.U256)
    (hArity : row.arity.val ≤ loc.length) (hEq : b₁.length = b₂.length) :
    MachStepSuffixRel (loc.length - row.arity.val + memoryEffectPushes row.effect) b₁ b₂
      (row.step opcodes ctx (setMachStack m (loc ++ b₁)))
      (row.step opcodes ctx (setMachStack m (loc ++ b₂))) := by
  unfold Jaune.MemoryRow.step
  by_cases hAvail : row.available opcodes = true
  · simp only [hAvail, ↓reduceIte, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
    obtain ⟨args, loc', hLen, hPop⟩ := popWords_exists_suffix m row.arity loc hArity
    rw [hPop b₁, hPop b₂]
    dsimp only
    rw [memoryExpansionCost_setMachStack, memoryExpansionCost_setMachStack,
      chargeGas_setMachStack, chargeGas_setMachStack]
    cases m.chargeGas (row.base args + m.memoryExpansionCost (row.effect.ranges args)) with
    | error e =>
      rcases e with ⟨r, m'⟩
      exact ⟨rfl, m', loc' ++ b₁, loc' ++ b₂, rfl, rfl⟩
    | ok m' =>
      simp only [setMachStack_returnData, setMachStack_memory]
      cases hApp : row.effect.apply ctx.calldata ctx.code m'.returnData args m'.memory with
      | none =>
        exact ⟨rfl, m', loc' ++ b₁, loc' ++ b₂, rfl, rfl⟩
      | some pair =>
        rcases pair with ⟨mem', optW⟩
        have hCnt := memoryEffect_apply_pushCount row.effect ctx.calldata ctx.code m'.returnData args m'.memory mem' optW hApp
        cases optW with
        | none =>
          simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hCnt
          exact ⟨{ m' with memory := mem' }, loc', by omega, rfl, rfl⟩
        | some w =>
          simp only [Option.isSome_some, ↓reduceIte] at hCnt
          change MachStepSuffixRel (loc.length - row.arity.val + memoryEffectPushes row.effect) b₁ b₂
            ((setMachStack { m' with memory := mem' } (loc' ++ b₁)).push w)
            ((setMachStack { m' with memory := mem' } (loc' ++ b₂)).push w)
          have hP := push_suffix_rel { m' with memory := mem' } w loc' b₁ b₂ hEq
          cases hp1 : (setMachStack { m' with memory := mem' } (loc' ++ b₁)).push w with
          | error e₁ =>
            rcases e₁ with ⟨r₁, m₁⟩
            cases hp2 : (setMachStack { m' with memory := mem' } (loc' ++ b₂)).push w with
            | ok _ => rw [hp1, hp2] at hP; exact False.elim hP
            | error e₂ =>
              rcases e₂ with ⟨r₂, m₂⟩
              rw [hp1, hp2] at hP; rcases hP with ⟨rfl, rfl, rfl⟩
              exact ⟨rfl, { m' with memory := mem' }, loc' ++ b₁, loc' ++ b₂, rfl, rfl⟩
          | ok m₁ =>
            cases hp2 : (setMachStack { m' with memory := mem' } (loc' ++ b₂)).push w with
            | error _ => rw [hp1, hp2] at hP; exact False.elim hP
            | ok m₂ =>
              rw [hp1, hp2] at hP; rcases hP with ⟨rfl, rfl⟩
              exact ⟨{ m' with memory := mem' }, w :: loc', by simp; omega, rfl, rfl⟩
  · simp only [hAvail, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
    exact ⟨rfl, m, loc ++ b₁, loc ++ b₂, rfl, rfl⟩

/-- `LogRow.step` lifted through `Frame.State.liftLog` preserves `HaltStepSuffixRel`. -/
theorem logRow_step_suffix (row : Jaune.LogRow) (ctx : Jaune.CallContext) (base : Jaune.Frame.State)
    (loc b₁ b₂ : List Jaune.U256) (hNeed : 2 + row.topics.val ≤ loc.length) :
    HaltStepSuffixRel (loc.length - (2 + row.topics.val)) b₁ b₂
      ((setStateStack base (loc ++ b₁)).liftLog (row.step ctx (setMachStack base.machine (loc ++ b₁))))
      ((setStateStack base (loc ++ b₂)).liftLog (row.step ctx (setMachStack base.machine (loc ++ b₂)))) := by
  cases loc with
  | nil => simp at hNeed
  | cons wOff rest1 =>
    cases rest1 with
    | nil => simp at hNeed; omega
    | cons wSz rest2 =>
      have hTop : row.topics.val ≤ rest2.length := by simp at hNeed; omega
      obtain ⟨topics, loc', hLen, hPop⟩ := popList_exists_suffix base.machine row.topics.val rest2 hTop
      unfold Jaune.LogRow.step
      simp only [bind, Except.bind, List.cons_append, popToNat_setMachStack, hPop b₁, hPop b₂]
      have hCost : ∀ stk, row.cost (setMachStack base.machine stk) wOff.toNat wSz.toNat =
          row.cost base.machine wOff.toNat wSz.toNat := fun _ => rfl
      rw [hCost, hCost, chargeGas_setMachStack, chargeGas_setMachStack]
      cases base.machine.chargeGas (row.cost base.machine wOff.toNat wSz.toNat) with
      | error e =>
        rcases e with ⟨r, m'⟩
        exact ⟨rfl, StateObsEq.of_setStateStack (base.withMachine m') _ _⟩
      | ok m' =>
        by_cases hStat : (!ctx.isStatic) = true
        · simp only [Jaune.Except.assert, hStat, ↓reduceIte]
          rw [readMemory_setMachStack, readMemory_setMachStack]
          cases hRm : m'.readMemory wOff.toNat wSz.toNat with
          | mk data m'' =>
            dsimp only [Jaune.Frame.State.liftLog, HaltStepSuffixRel]
            exact ⟨loc', by simp; omega,
              (base.withMachine m'').addLog ⟨ctx.recipient, topics, data⟩, rfl, rfl⟩
        · simp only [Jaune.Except.assert, hStat, Bool.false_eq_true, ↓reduceIte,
            Jaune.Frame.State.liftLog]
          exact ⟨rfl, StateObsEq.of_setStateStack (base.withMachine m') _ _⟩

/-- Pop and push arity for `Jaune.ReadRow`. -/
def readTargetPops : Jaune.ReadTarget → Nat
  | .recipient => 0
  | _ => 1

def readResultExtraPops : {t : Jaune.ReadTarget} → Jaune.ReadResult t → Nat
  | _, .push _ => 0
  | _, .copyCode _ => 3

def readResultPushes : {t : Jaune.ReadTarget} → Jaune.ReadResult t → Nat
  | _, .push _ => 1
  | _, .copyCode _ => 0

theorem applyReadTouch_setStateStack (rules : Jaune.ForkRules) (t : Jaune.ReadTouch)
    (s : Jaune.Frame.State) (stk : List Jaune.U256) :
    (setStateStack s stk).applyReadTouch rules t =
      setStateStack (s.applyReadTouch rules t) stk := by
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

/-- `ReadRow.step` lifted through `Frame.State.liftRead` preserves `HaltStepSuffixRel`. -/
theorem readRow_step_suffix (row : Jaune.ReadRow) (rules : Jaune.ForkRules)
    (ctx : Jaune.CallContext) (base : Jaune.Frame.State) (loc b₁ b₂ : List Jaune.U256)
    (hNeed : readTargetPops row.target + readResultExtraPops row.result ≤ loc.length)
    (hEq : b₁.length = b₂.length) :
    HaltStepSuffixRel
      (loc.length - (readTargetPops row.target + readResultExtraPops row.result) + readResultPushes row.result)
      b₁ b₂
      ((setStateStack base (loc ++ b₁)).liftRead rules (row.step rules ctx base.readView))
      ((setStateStack base (loc ++ b₂)).liftRead rules (row.step rules ctx base.readView)) := by
  rcases row with ⟨avail, target, price, res⟩
  unfold Jaune.Frame.State.liftRead Jaune.ReadRow.step
  dsimp only [setStateStack_machine]
  by_cases hAv : (!avail rules.opcodes) = true
  · simp only [hAv, ↓reduceIte]
    exact ⟨rfl, StateObsEq.of_setStateStack (base.applyReadTouch rules {}) _ _⟩
  · simp only [hAv, Bool.false_eq_true, ↓reduceIte]
    have hPopTarget : ∃ (key : target.Key) (loc1 : List Jaune.U256),
        loc1.length + readTargetPops target = loc.length ∧
        ∀ b, target.pop (setMachStack base.machine (loc ++ b)) = .ok (key, setMachStack base.machine (loc1 ++ b)) := by
      cases target with
      | recipient => exact ⟨(), loc, Nat.add_zero _, fun _ => rfl⟩
      | account =>
        cases loc with
        | nil => simp [readTargetPops] at hNeed
        | cons x xs => exact ⟨x.toAddress, xs, by simp [readTargetPops], fun _ => rfl⟩
      | slot =>
        cases loc with
        | nil => simp [readTargetPops] at hNeed
        | cons x xs => exact ⟨x, xs, by simp [readTargetPops], fun _ => rfl⟩
      | transient =>
        cases loc with
        | nil => simp [readTargetPops] at hNeed
        | cons x xs => exact ⟨x, xs, by simp [readTargetPops], fun _ => rfl⟩
    obtain ⟨key, loc1, hLen1, hPop1⟩ := hPopTarget
    rw [hPop1 b₁, hPop1 b₂]
    dsimp only
    generalize hq : price.quote rules ctx base.readView key = q
    cases res with
    | push f =>
      dsimp only [Jaune.ReadResult.finish, readResultExtraPops, readResultPushes] at hNeed ⊢
      rw [chargeGas_setMachStack, chargeGas_setMachStack]
      cases base.machine.chargeGas q.1 with
      | error e =>
        rcases e with ⟨r, m'⟩
        dsimp only [HaltStepSuffixRel]
        rw [withMachine_setStateStack, withMachine_setStateStack,
          withMachine_setMachStack, withMachine_setMachStack,
          applyReadTouch_setStateStack, applyReadTouch_setStateStack]
        exact ⟨rfl, StateObsEq.of_setStateStack ((base.withMachine m').applyReadTouch rules { warmed := q.2 }) _ _⟩
      | ok m1 =>
        dsimp only
        have hP := push_suffix_rel m1 (f ctx base.readView.world key) loc1 b₁ b₂ hEq
        cases hp1 : (setMachStack m1 (loc1 ++ b₁)).push (f ctx base.readView.world key) with
        | error e₁ =>
          rcases e₁ with ⟨r₁, m₁⟩
          cases hp2 : (setMachStack m1 (loc1 ++ b₂)).push (f ctx base.readView.world key) with
          | ok _ => rw [hp1, hp2] at hP; exact False.elim hP
          | error e₂ =>
            rcases e₂ with ⟨r₂, m₂⟩
            rw [hp1, hp2] at hP; rcases hP with ⟨rfl, rfl, rfl⟩
            dsimp only [HaltStepSuffixRel]
            rw [withMachine_setStateStack, withMachine_setStateStack,
              withMachine_setMachStack, withMachine_setMachStack,
              applyReadTouch_setStateStack, applyReadTouch_setStateStack]
            exact ⟨rfl, StateObsEq.of_setStateStack
              ((base.withMachine m1).applyReadTouch rules { warmed := q.2, read := target.readKey ctx key }) _ _⟩
        | ok m₁ =>
          cases hp2 : (setMachStack m1 (loc1 ++ b₂)).push (f ctx base.readView.world key) with
          | error _ => rw [hp1, hp2] at hP; exact False.elim hP
          | ok m₂ =>
            rw [hp1, hp2] at hP; rcases hP with ⟨rfl, rfl⟩
            dsimp only [HaltStepSuffixRel]
            refine ⟨(f ctx base.readView.world key) :: loc1, by simp; omega,
              (base.withMachine m1).applyReadTouch rules { warmed := q.2, read := target.readKey ctx key }, ?_, ?_⟩
            · rw [withMachine_setStateStack, withMachine_setMachStack, applyReadTouch_setStateStack]
            · rw [withMachine_setStateStack, withMachine_setMachStack, applyReadTouch_setStateStack]
    | copyCode perWord =>
      dsimp only [Jaune.ReadResult.finish, readResultExtraPops, readResultPushes] at hNeed ⊢
      cases loc1 with
      | nil => simp at hLen1; omega
      | cons wd r1 =>
        cases r1 with
        | nil => simp at hLen1; omega
        | cons wo r2 =>
          cases r2 with
          | nil => simp at hLen1; omega
          | cons wn loc2 =>
            simp only [List.cons_append, popToNat_setMachStack, memoryExpansionCost_setMachStack]
            rw [chargeGas_setMachStack, chargeGas_setMachStack]
            cases base.machine.chargeGas
                (q.1 + perWord * Jaune.ceilDiv wn.toNat 32 + base.machine.memoryExpansionCost [(wd.toNat, wn.toNat)]) with
            | error e =>
              rcases e with ⟨r, m'⟩
              dsimp only [HaltStepSuffixRel]
              rw [withMachine_setStateStack, withMachine_setStateStack,
                withMachine_setMachStack, withMachine_setMachStack,
                applyReadTouch_setStateStack, applyReadTouch_setStateStack]
              exact ⟨rfl, StateObsEq.of_setStateStack ((base.withMachine m').applyReadTouch rules { warmed := q.2 }) _ _⟩
            | ok m4 =>
              dsimp only [HaltStepSuffixRel]
              rw [writeMemory_setMachStack, writeMemory_setMachStack]
              refine ⟨loc2, by simp at hLen1; omega,
                (base.withMachine (m4.writeMemory wd.toNat
                  (Jaune.ByteArray.sliceD (Jaune.State.get base.readView.world.state key).code wo.toNat wn.toNat
                    (Jaune.HaltOp.toUInt8 .stop)))).applyReadTouch rules
                  { warmed := q.2, read := Jaune.ReadTarget.account.readKey ctx key }, ?_, ?_⟩
              · rw [withMachine_setStateStack, withMachine_setMachStack, applyReadTouch_setStateStack]
              · rw [withMachine_setStateStack, withMachine_setMachStack, applyReadTouch_setStateStack]

theorem applyStoreTouch_setStateStack (rules : Jaune.ForkRules) (recip : Jaune.Address)
    (t : Jaune.StoreTouch) (s : Jaune.Frame.State) (stk : List Jaune.U256) :
    (setStateStack s stk).applyStoreTouch rules recip t =
      setStateStack (s.applyStoreTouch rules recip t) stk := by
  unfold Jaune.Frame.State.applyStoreTouch
  cases t.readStorage <;> cases t.warmKey <;> cases t.newRefund <;> cases t.readAccount <;> cases t.write <;>
    try rfl
  all_goals rename_i w; cases w <;> rfl

/-- `SSTORE` (`Family.store .persistent`) preserves `HaltStepSuffixRel`. -/
theorem sstoreRow_step_suffix (rules : Jaune.ForkRules) (ctx : Jaune.CallContext)
    (base : Jaune.Frame.State) (loc b₁ b₂ : List Jaune.U256) (hNeed : 2 ≤ loc.length) :
    HaltStepSuffixRel (loc.length - 2) b₁ b₂
      ((setStateStack base (loc ++ b₁)).liftStore rules ctx.recipient
        ((Jaune.SstoreRow.ofRules rules).step ctx.isStatic (base.slotView ctx.recipient ctx.tx.originalState)))
      ((setStateStack base (loc ++ b₂)).liftStore rules ctx.recipient
        ((Jaune.SstoreRow.ofRules rules).step ctx.isStatic (base.slotView ctx.recipient ctx.tx.originalState))) := by
  generalize hRow : Jaune.SstoreRow.ofRules rules = row
  unfold Jaune.Frame.State.liftStore Jaune.SstoreRow.step
  dsimp only [setStateStack_machine]
  by_cases hSF : (row.staticFirst && ctx.isStatic) = true
  · simp only [hSF, ↓reduceIte]
    exact ⟨rfl, StateObsEq.of_setStateStack (base.applyStoreTouch rules ctx.recipient {}) _ _⟩
  · simp only [hSF, Bool.false_eq_true, ↓reduceIte]
    cases loc with
    | nil => simp at hNeed
    | cons k rest1 =>
      cases rest1 with
      | nil => simp at hNeed
      | cons v loc2 =>
        simp only [List.cons_append, pop_setMachStack, setMachStack_gasLeft]
        by_cases hSent : base.machine.gasLeft < row.sentry (row.tracksWarmth && (base.slotView ctx.recipient ctx.tx.originalState k).cold)
        · simp only [hSent, ↓reduceIte]
          rw [withMachine_setStateStack, withMachine_setStateStack,
            withMachine_setMachStack, withMachine_setMachStack,
            applyStoreTouch_setStateStack, applyStoreTouch_setStateStack]
          exact ⟨rfl, StateObsEq.of_setStateStack ((base.withMachine base.machine).applyStoreTouch rules ctx.recipient {}) _ _⟩
        · simp only [hSent, ↓reduceIte]
          have hCred : ∀ stk,
              (setMachStack base.machine stk).creditStateGasRefund
                (row.stateGasRefund v (base.slotView ctx.recipient ctx.tx.originalState k).original
                  (base.slotView ctx.recipient ctx.tx.originalState k).current) =
              setMachStack (base.machine.creditStateGasRefund
                (row.stateGasRefund v (base.slotView ctx.recipient ctx.tx.originalState k).original
                  (base.slotView ctx.recipient ctx.tx.originalState k).current)) stk := fun _ => rfl
          rw [hCred, hCred, chargeGas_setMachStack, chargeGas_setMachStack]
          cases (base.machine.creditStateGasRefund _).chargeGas _ with
          | error e =>
            rcases e with ⟨r, m'⟩
            dsimp only [HaltStepSuffixRel]
            rw [withMachine_setStateStack, withMachine_setStateStack,
              withMachine_setMachStack, withMachine_setMachStack,
              applyStoreTouch_setStateStack, applyStoreTouch_setStateStack]
            exact ⟨rfl, StateObsEq.of_setStateStack ((base.withMachine m').applyStoreTouch rules ctx.recipient _) _ _⟩
          | ok m4 =>
            dsimp only
            rw [chargeStateGas_setMachStack, chargeStateGas_setMachStack]
            cases m4.chargeStateGas _ with
            | error e =>
              rcases e with ⟨r, m'⟩
              dsimp only [HaltStepSuffixRel]
              rw [withMachine_setStateStack, withMachine_setStateStack,
                withMachine_setMachStack, withMachine_setMachStack,
                applyStoreTouch_setStateStack, applyStoreTouch_setStateStack]
              exact ⟨rfl, StateObsEq.of_setStateStack ((base.withMachine m').applyStoreTouch rules ctx.recipient _) _ _⟩
            | ok m5 =>
              by_cases hSt2 : (!row.staticFirst && ctx.isStatic) = true
              · simp only [hSt2, ↓reduceIte, HaltStepSuffixRel]
                rw [withMachine_setStateStack, withMachine_setStateStack,
                  withMachine_setMachStack, withMachine_setMachStack,
                  applyStoreTouch_setStateStack, applyStoreTouch_setStateStack]
                exact ⟨trivial, StateObsEq.of_setStateStack _ _ _⟩
              · simp only [hSt2, Bool.false_eq_true, ↓reduceIte, HaltStepSuffixRel]
                rw [withMachine_setStateStack, withMachine_setStateStack,
                  withMachine_setMachStack, withMachine_setMachStack,
                  applyStoreTouch_setStateStack, applyStoreTouch_setStateStack]
                exact ⟨loc2, by simp, _, rfl, rfl⟩

/-- `TSTORE` (`Family.store .transient`) preserves `HaltStepSuffixRel`. -/
theorem tstoreRow_step_suffix (rules : Jaune.ForkRules) (ctx : Jaune.CallContext)
    (base : Jaune.Frame.State) (loc b₁ b₂ : List Jaune.U256) (hNeed : 2 ≤ loc.length) :
    HaltStepSuffixRel (loc.length - 2) b₁ b₂
      ((setStateStack base (loc ++ b₁)).liftStore rules ctx.recipient
        ((Jaune.TstoreRow.ofRules rules).step rules.opcodes ctx.isStatic))
      ((setStateStack base (loc ++ b₂)).liftStore rules ctx.recipient
        ((Jaune.TstoreRow.ofRules rules).step rules.opcodes ctx.isStatic)) := by
  generalize hRow : Jaune.TstoreRow.ofRules rules = row
  unfold Jaune.Frame.State.liftStore Jaune.TstoreRow.step
  dsimp only [setStateStack_machine]
  by_cases hAv : (!row.available rules.opcodes) = true
  · simp only [hAv, ↓reduceIte]
    exact ⟨rfl, StateObsEq.of_setStateStack (base.applyStoreTouch rules ctx.recipient {}) _ _⟩
  · simp only [hAv, Bool.false_eq_true, ↓reduceIte]
    by_cases hSF : (row.staticFirst && ctx.isStatic) = true
    · simp only [hSF, ↓reduceIte]
      exact ⟨rfl, StateObsEq.of_setStateStack (base.applyStoreTouch rules ctx.recipient {}) _ _⟩
    · simp only [hSF, Bool.false_eq_true, ↓reduceIte]
      cases loc with
      | nil => simp at hNeed
      | cons k rest1 =>
        cases rest1 with
        | nil => simp at hNeed
        | cons v loc2 =>
          simp only [List.cons_append, pop_setMachStack]
          rw [chargeGas_setMachStack, chargeGas_setMachStack]
          cases base.machine.chargeGas row.gasCost with
          | error e =>
            rcases e with ⟨r, m'⟩
            dsimp only [HaltStepSuffixRel]
            rw [withMachine_setStateStack, withMachine_setStateStack,
              withMachine_setMachStack, withMachine_setMachStack,
              applyStoreTouch_setStateStack, applyStoreTouch_setStateStack]
            exact ⟨rfl, StateObsEq.of_setStateStack ((base.withMachine m').applyStoreTouch rules ctx.recipient {}) _ _⟩
          | ok m3 =>
            by_cases hSt2 : (!row.staticFirst && ctx.isStatic) = true
            · simp only [hSt2, ↓reduceIte, HaltStepSuffixRel]
              rw [withMachine_setStateStack, withMachine_setStateStack,
                withMachine_setMachStack, withMachine_setMachStack,
                applyStoreTouch_setStateStack, applyStoreTouch_setStateStack]
              exact ⟨trivial, StateObsEq.of_setStateStack ((base.withMachine m3).applyStoreTouch rules ctx.recipient {}) _ _⟩
            · simp only [hSt2, Bool.false_eq_true, ↓reduceIte, HaltStepSuffixRel]
              refine ⟨loc2, by simp, (base.withMachine m3).applyStoreTouch rules ctx.recipient
                { write := some (.transient k v) }, ?_, ?_⟩
              · rw [withMachine_setStateStack, withMachine_setMachStack, applyStoreTouch_setStateStack]
              · rw [withMachine_setStateStack, withMachine_setMachStack, applyStoreTouch_setStateStack]

/-! ## 3. PC-Independence & `coreOpStackSpec` Alignment -/

private theorem wordRow_step_pc_irrel (row : Jaune.WordRow) (opcodes : Jaune.OpcodeRules)
    (pc₁ pc₂ : Nat) (ctx : Jaune.CallContext) (m : Jaune.Machine)
    (hIrrel : ∀ args ms rd gl,
      row.result.map (· args ⟨⟨pc₁, ctx⟩, ms, rd, gl⟩) =
      row.result.map (· args ⟨⟨pc₂, ctx⟩, ms, rd, gl⟩)) :
    row.step opcodes ⟨pc₁, ctx⟩ m = row.step opcodes ⟨pc₂, ctx⟩ m := by
  unfold Jaune.WordRow.step
  by_cases hAv : row.available opcodes = true
  · simp only [hAv, ↓reduceIte, bind, Except.bind, pure, Except.pure]
    cases m.popWords row.arity with
    | error _ => rfl
    | ok pair =>
      rcases pair with ⟨args, m1⟩
      dsimp only
      cases m1.chargeGas (row.cost args) with
      | error _ => rfl
      | ok m2 =>
        dsimp only
        have hEq := hIrrel args m2.memory.size m2.returnData m2.gasLeft
        cases hRes : row.result with
        | none => rfl
        | some f =>
          rw [hRes] at hEq
          simp only [Option.map_some, Option.some.injEq] at hEq
          dsimp only
          rw [hEq]
  · simp only [hAv, Bool.false_eq_true, ↓reduceIte]; rfl

/-- Every `PlainOp` except `PC` (`0x58`, disallowed by `isAllowedCoreOp`) is PC-independent. -/
theorem plainOp_stepCore_pc_irrel (op : Jaune.PlainOp) (hne : op ≠ .pc)
    (pc₁ pc₂ : Nat) (ctx : Jaune.CallContext) (s : Jaune.Frame.State) :
    Jaune.PlainOp.stepCore pc₁ ctx s op = Jaune.PlainOp.stepCore pc₂ ctx s op := by
  unfold Jaune.PlainOp.stepCore Jaune.Family.step
  cases op <;> dsimp only [Jaune.PlainOp.family] <;>
    first
      | exact absurd rfl hne
      | (congr 1; funext m; exact wordRow_step_pc_irrel _ _ pc₁ pc₂ ctx m (fun _ _ _ _ => rfl))
      | rfl

/-- Stack spec `(pops, pushes, reqDepth)` of a `Jaune.Family` row. -/
def familyStackSpec : Jaune.Family → Option (Nat × Nat × Nat)
  | .word row => some (row.arity.val, if row.result.isSome then 1 else 0, row.arity.val)
  | .shuffle row =>
    match row.shuffle with
    | some (.dup k) => some (0, 1, k + 1)
    | some (.swap k) => some (0, 0, k + 2)
    | _ => none
  | .memory row => some (row.arity.val, memoryEffectPushes row.effect, row.arity.val)
  | .log row => some (2 + row.topics.val, 0, 2 + row.topics.val)
  | .read row =>
    let p := readTargetPops row.target + readResultExtraPops row.result
    some (p, readResultPushes row.result, p)
  | .store _ => some (2, 0, 2)

private theorem allowedCoreOp_spec_matches :
    ∀ op : UInt8,
      (match coreOpStackSpec op with
      | none => true
      | some spec =>
        if op == 0x5f then spec == (0, 1, 0)
        else
          match Jaune.UInt8.toOpClass op with
          | .plain =>
            match Jaune.UInt8.toPlainOp op with
            | some po => (po != .pc) && (familyStackSpec (Jaune.PlainOp.family po) == some spec)
            | none => false
          | .message =>
            match Jaune.UInt8.toMessageOp op with
            | some .call => spec == (7, 1, 7)
            | some .create2 => spec == (4, 1, 4)
            | some .staticcall => spec == (6, 1, 6)
            | _ => false
          | _ => false) = true := by
  decide

/-! ## 4. `CALL` / `STATICCALL` & Multi-Frame `enter`/`settle`/`resumeCaller` Suffix Lemmas -/

/-- Outcome relation for `Jaune.MessageOp.Outcome`. -/
def MsgOutcomeSuffixRel (hNext : Nat) (b₁ b₂ : List Jaune.U256)
    (o₁ o₂ : Jaune.MessageOp.Outcome) : Prop :=
  match o₁, o₂ with
  | .done r₁, .done r₂ => HaltStepSuffixRel hNext b₁ b₂ r₁ r₂
  | .spawn c₁ p₁, .spawn c₂ p₂ =>
      c₁.message = c₂.message ∧ p₁ = p₂ ∧
      ∃ loc', loc'.length + 1 = hNext ∧ StateSuffixRel loc' b₁ b₂ c₁.checkpoint c₂.checkpoint
  | _, _ => False

theorem enter_setStateStack (msg : Jaune.Message) (base : Jaune.Frame.State) (stk : List Jaune.U256) :
    Jaune.enter ⟨msg, setStateStack base stk⟩ = Jaune.enter ⟨msg, base⟩ := rfl

theorem settle_setStateStack (msg : Jaune.Message) (base : Jaune.Frame.State) (stk : List Jaune.U256)
    (exit : Jaune.Frame.Exit) :
    Jaune.settle ⟨msg, setStateStack base stk⟩ exit = Jaune.settle ⟨msg, base⟩ exit := rfl

private theorem absorbMeters_setMachStack (rules : Jaune.ForkRules) (p : Jaune.Pending)
    (m : Jaune.Machine) (stk : List Jaune.U256) (r : Jaune.Frame.Result) :
    Jaune.absorbMeters rules p (setMachStack m stk) r =
      setMachStack (Jaune.absorbMeters rules p m r) stk := by
  unfold Jaune.absorbMeters setMachStack
  cases rules.stateGas with
  | none => rfl
  | some st =>
    dsimp only
    by_cases hf : r.failed = true
    · simp only [hf, ↓reduceIte]
      by_cases hna : p.newAccountCharged = true
      · simp only [hna, ↓reduceIte]; rfl
      · simp only [hna, Bool.false_eq_true, ↓reduceIte]
    · simp only [hf, Bool.false_eq_true, ↓reduceIte]; rfl

private theorem finishTarget_setMachStack (target : Jaune.ReturnTarget) (r : Jaune.Frame.Result)
    (m : Jaune.Machine) (stk : List Jaune.U256) :
    Jaune.finishTarget target r (setMachStack m stk) =
      setMachStack (Jaune.finishTarget target r m) (target.status r :: stk) := by
  cases target <;> rfl

private theorem resume_merged_suffix (rules : Jaune.ForkRules) (pending : Jaune.Pending)
    (r : Jaune.Frame.Result) (base : Jaune.Frame.State) (loc b₁ b₂ : List Jaune.U256)
    (hEq : b₁.length = b₂.length) :
    let ws := match r with
      | .success _ _ _ w sub _ => (w, base.substate.absorb rules sub)
      | _ => (base.world, match rules.stateGas with
                          | none => base.substate.keepTouch r.trail
                          | some _ => base.substate)
    let m1 : Jaune.Frame.State := ⟨Jaune.absorbMeters rules pending (setMachStack base.machine (loc ++ b₁)) r, ws.1, ws.2, base.trail.absorb r.trail⟩
    let m2 : Jaune.Frame.State := ⟨Jaune.absorbMeters rules pending (setMachStack base.machine (loc ++ b₂)) r, ws.1, ws.2, base.trail.absorb r.trail⟩
    let run1 : Except (Except Jaune.Fault Jaune.Frame.Exit) Jaune.Frame.State :=
      match (if m1.machine.stack.length < 1024 then Except.ok { m1 with machine := Jaune.finishTarget pending.target r m1.machine } else Except.error (.stackOverflow .none, m1)) with
      | .error (reason, st) => .error (.ok (.halted reason st))
      | .ok st => .ok st
    let run2 : Except (Except Jaune.Fault Jaune.Frame.Exit) Jaune.Frame.State :=
      match (if m2.machine.stack.length < 1024 then Except.ok { m2 with machine := Jaune.finishTarget pending.target r m2.machine } else Except.error (.stackOverflow .none, m2)) with
      | .error (reason, st) => .error (.ok (.halted reason st))
      | .ok st => .ok st
    match run1, run2 with
    | .error out₁, .error out₂ => ExitObsEq out₁ out₂
    | .ok t₁, .ok t₂ =>
        ∃ loc', loc'.length = loc.length + 1 ∧ StateSuffixRel loc' b₁ b₂ t₁ t₂
    | _, _ => False := by
  dsimp only
  simp only [absorbMeters_setMachStack, setMachStack_stack, List.length_append, hEq]
  by_cases hRoom : loc.length + b₂.length < 1024
  · simp only [hRoom, ↓reduceIte, finishTarget_setMachStack]
    exact ⟨pending.target.status r :: loc, by simp,
      ⟨Jaune.finishTarget pending.target r (Jaune.absorbMeters rules pending base.machine r),
       (match r with
        | .success _ _ _ w sub _ => (w, base.substate.absorb rules sub)
        | _ => (base.world, match rules.stateGas with
                            | none => base.substate.keepTouch r.trail
                            | some _ => base.substate)).1,
       (match r with
        | .success _ _ _ w sub _ => (w, base.substate.absorb rules sub)
        | _ => (base.world, match rules.stateGas with
                            | none => base.substate.keepTouch r.trail
                            | some _ => base.substate)).2,
       base.trail.absorb r.trail⟩, rfl, rfl⟩
  · simp only [hRoom, ↓reduceIte]
    exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- `Jaune.resumeCaller` preserves `StateSuffixRel` (pushing the child's status word) or yields
    observably equivalent halts. -/
theorem resumeCaller_suffix (rules : Jaune.ForkRules) (msg : Jaune.Message)
    (pending : Jaune.Pending) (res : Except Jaune.Fault Jaune.Frame.Result)
    (base : Jaune.Frame.State) (loc b₁ b₂ : List Jaune.U256) (hEq : b₁.length = b₂.length) :
    match Jaune.resumeCaller rules ⟨msg, setStateStack base (loc ++ b₁)⟩ pending res,
          Jaune.resumeCaller rules ⟨msg, setStateStack base (loc ++ b₂)⟩ pending res with
    | .error out₁, .error out₂ => ExitObsEq out₁ out₂
    | .ok t₁, .ok t₂ =>
        ∃ loc', loc'.length = loc.length + 1 ∧ StateSuffixRel loc' b₁ b₂ t₁ t₂
    | _, _ => False := by
  cases res with
  | error fault => rfl
  | ok r =>
    unfold Jaune.resumeCaller Jaune.resume
    dsimp only [setStateStack_machine]
    by_cases hSG : rules.stateGas.isSome = true
    · simp only [hSG, ↓reduceIte, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
      by_cases hFail : r.failed = true
      · simp only [hFail, ↓reduceIte]
        by_cases hOk : r.stateGas.committedSpill = 0 ∧ r.stateGas.spilled = 0 ∧
            r.stateGas.left = r.stateGas.baseline
        · simp only [hOk, absorbMeters_setMachStack, setMachStack_stack, List.length_append, hEq]
          by_cases hRoom : loc.length + b₂.length < 1024
          · simp only [hRoom, ↓reduceIte, finishTarget_setMachStack]
            exact ⟨pending.target.status r :: loc, by simp, ⟨_, _, _, _⟩, rfl, rfl⟩
          · simp only [hRoom, ↓reduceIte]; exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
        · simp only [hOk, ↓reduceIte]; rfl
      · simp only [hFail]
        by_cases hOk : r.stateGas.committedSpill = 0
        · simp only [hOk, ↓reduceIte, absorbMeters_setMachStack, setMachStack_stack, List.length_append, hEq]
          by_cases hRoom : loc.length + b₂.length < 1024
          · simp only [hRoom, ↓reduceIte, finishTarget_setMachStack]
            exact ⟨pending.target.status r :: loc, by simp, ⟨_, _, _, _⟩, rfl, rfl⟩
          · simp only [hRoom, ↓reduceIte]; exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
        · simp only [hOk, ↓reduceIte]; rfl
    · simp only [hSG, Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
        absorbMeters_setMachStack, setMachStack_stack, List.length_append, hEq]
      by_cases hRoom : loc.length + b₂.length < 1024
      · simp only [hRoom, ↓reduceIte, finishTarget_setMachStack]
        exact ⟨pending.target.status r :: loc, by simp, ⟨_, _, _, _⟩, rfl, rfl⟩
      · simp only [hRoom, ↓reduceIte]; exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

private theorem accessDelegation_setStateStack (rules : Jaune.ForkRules) (s : Jaune.Frame.State)
    (stk : List Jaune.U256) (addr : Jaune.Address) :
    Jaune.ForkRules.accessDelegation rules (setStateStack s stk) addr =
      let ⟨d, a, c, g, s'⟩ := Jaune.ForkRules.accessDelegation rules s addr
      ⟨d, a, c, g, setStateStack s' stk⟩ := by
  unfold Jaune.ForkRules.accessDelegation Jaune.GasSchedule.accessDelegation
  by_cases h : rules.delegationEnabled = true
  · simp only [h, ↓reduceIte, setStateStack_code, setStateStack_accessedAddresses]
    cases Jaune.getDelegatedCodeAddress (s.code addr) <;> rfl
  · simp only [h, Bool.false_eq_true, ↓reduceIte]; rfl

private theorem completeDelegationAccess_setStateStack (s : Jaune.Frame.State)
    (stk : List Jaune.U256) (d : Bool) (addr : Jaune.Address) :
    Jaune.completeDelegationAccess (setStateStack s stk) d addr =
      let ⟨c, s'⟩ := Jaune.completeDelegationAccess s d addr
      ⟨c, setStateStack s' stk⟩ := by
  unfold Jaune.completeDelegationAccess
  cases d <;> rfl

private theorem prepareCall_step_suffix (ctx : Jaune.CallContext) (base : Jaune.Frame.State)
    (gas : Nat) (val : Jaune.U256) (caller target codeAddr : Jaune.Address)
    (transVal isStat : Bool) (inIdx inSz outIdx outSz : Nat) (code : ByteArray) (disPrec : Bool)
    (loc b₁ b₂ : List Jaune.U256) (hEq : b₁.length = b₂.length) :
    MsgOutcomeSuffixRel (loc.length + 1) b₁ b₂
      (Jaune.prepareCall.step ctx (setStateStack base (loc ++ b₁)) gas val caller target codeAddr
        transVal isStat inIdx inSz outIdx outSz code disPrec)
      (Jaune.prepareCall.step ctx (setStateStack base (loc ++ b₂)) gas val caller target codeAddr
        transVal isStat inIdx inSz outIdx outSz code disPrec) := by
  unfold Jaune.prepareCall.step
  by_cases hDep : ctx.depthLeft = 0
  · simp only [hDep, ↓reduceIte, Jaune.MessageOp.Outcome.ofExcept, bind, Except.bind, pure, Except.pure]
    generalize hBase' : (base.withReturnData []).withGasLeft (base.gasLeft + gas) = base'
    have hEq' : ∀ stk,
        ((setStateStack base stk).withReturnData []).withGasLeft
          (((setStateStack base stk).withReturnData []).gasLeft + gas) = setStateStack base' stk := by
      intro stk; rw [← hBase']; rfl
    rw [hEq' (loc ++ b₁), hEq' (loc ++ b₂)]
    have hP := push_suffix_rel base'.machine 0 loc b₁ b₂ hEq
    unfold Jaune.Frame.State.push Jaune.Frame.State.liftMachine
    dsimp only [setStateStack_machine]
    cases hp1 : (setMachStack base'.machine (loc ++ b₁)).push 0 with
    | error e₁ =>
      rcases e₁ with ⟨r₁, m₁⟩
      cases hp2 : (setMachStack base'.machine (loc ++ b₂)).push 0 with
      | ok _ => rw [hp1, hp2] at hP; exact False.elim hP
      | error e₂ =>
        rcases e₂ with ⟨r₂, m₂⟩
        rw [hp1, hp2] at hP; rcases hP with ⟨rfl, rfl, rfl⟩
        exact ⟨rfl, StateObsEq.of_setStateStack base' _ _⟩
    | ok m₁ =>
      cases hp2 : (setMachStack base'.machine (loc ++ b₂)).push 0 with
      | error _ => rw [hp1, hp2] at hP; exact False.elim hP
      | ok m₂ =>
        rw [hp1, hp2] at hP; rcases hP with ⟨rfl, rfl⟩
        exact ⟨0 :: loc, by simp, base', by rw [withMachine_setStateStack_mach], by rw [withMachine_setStateStack_mach]⟩
  · simp only [hDep, ↓reduceIte]
    exact ⟨rfl, rfl, loc, rfl, base.withReturnData [], rfl, rfl⟩

private theorem prepareCallAmsterdam_step_suffix (ctx : Jaune.CallContext) (st : Jaune.StateGasRules)
    (base : Jaune.Frame.State) (gas resv : Nat) (val : Jaune.U256)
    (caller target codeAddr : Jaune.Address) (transVal isStat : Bool)
    (inIdx inSz outIdx outSz : Nat) (code : ByteArray) (disPrec newAcc insuff : Bool)
    (loc b₁ b₂ : List Jaune.U256) (hEq : b₁.length = b₂.length) :
    MsgOutcomeSuffixRel (loc.length + 1) b₁ b₂
      (Jaune.prepareCallAmsterdam.step ctx st (setStateStack base (loc ++ b₁)) gas resv val caller
        target codeAddr transVal isStat inIdx inSz outIdx outSz code disPrec newAcc insuff)
      (Jaune.prepareCallAmsterdam.step ctx st (setStateStack base (loc ++ b₂)) gas resv val caller
        target codeAddr transVal isStat inIdx inSz outIdx outSz code disPrec newAcc insuff) := by
  unfold Jaune.prepareCallAmsterdam.step
  by_cases hFail : ctx.depthLeft = 0 ∨ insuff = true
  · simp only [hFail, ↓reduceIte, Jaune.MessageOp.Outcome.ofExcept, bind, Except.bind, pure, Except.pure]
    generalize hS : (let s1 := (base.withReturnData []).restoreChildGas gas resv
                     if newAcc = true then s1.creditStateGasRefund st.newAccount else s1) = sPre
    have hEqPre : ∀ stk,
        (let s1 := ((setStateStack base stk).withReturnData []).restoreChildGas gas resv
         if newAcc = true then s1.creditStateGasRefund st.newAccount else s1) =
        setStateStack sPre stk := by
      intro stk; rw [← hS]; cases newAcc <;> rfl
    rw [hEqPre (loc ++ b₁), hEqPre (loc ++ b₂)]
    have hP := push_suffix_rel sPre.machine 0 loc b₁ b₂ hEq
    unfold Jaune.Frame.State.push Jaune.Frame.State.liftMachine
    dsimp only [setStateStack_machine]
    cases hp1 : (setMachStack sPre.machine (loc ++ b₁)).push 0 with
    | error e₁ =>
      rcases e₁ with ⟨r₁, m₁⟩
      cases hp2 : (setMachStack sPre.machine (loc ++ b₂)).push 0 with
      | ok _ => rw [hp1, hp2] at hP; exact False.elim hP
      | error e₂ =>
        rcases e₂ with ⟨r₂, m₂⟩
        rw [hp1, hp2] at hP; rcases hP with ⟨rfl, rfl, rfl⟩
        exact ⟨rfl, StateObsEq.of_setStateStack sPre _ _⟩
    | ok m₁ =>
      cases hp2 : (setMachStack sPre.machine (loc ++ b₂)).push 0 with
      | error _ => rw [hp1, hp2] at hP; exact False.elim hP
      | ok m₂ =>
        rw [hp1, hp2] at hP; rcases hP with ⟨rfl, rfl⟩
        exact ⟨0 :: loc, by simp, sPre, by rw [withMachine_setStateStack_mach], by rw [withMachine_setStateStack_mach]⟩
  · simp only [hFail, ↓reduceIte]
    exact ⟨rfl, rfl, loc, rfl, base.withReturnData [], rfl, rfl⟩

/-- `MessageOp.step` for `.call` preserves `MsgOutcomeSuffixRel`. -/
theorem messageOp_call_suffix (ctx : Jaune.CallContext) (base : Jaune.Frame.State)
    (loc b₁ b₂ : List Jaune.U256) (hNeed : 7 ≤ loc.length) (hEq : b₁.length = b₂.length) :
    MsgOutcomeSuffixRel (loc.length - 7 + 1) b₁ b₂
      (Jaune.MessageOp.step ctx (setStateStack base (loc ++ b₁)) .call)
      (Jaune.MessageOp.step ctx (setStateStack base (loc ++ b₂)) .call) := by
  rcases loc with _ | ⟨wGas, _ | ⟨wCallee, _ | ⟨wVal, _ | ⟨wInI, _ | ⟨wInS, _ | ⟨wOutI, _ | ⟨wOutS, loc'⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hNeed)
  have hLenEq : (wGas :: wCallee :: wVal :: wInI :: wInS :: wOutI :: wOutS :: loc').length - 7 + 1 =
      loc'.length + 1 := by simp
  rw [hLenEq]
  unfold Jaune.MessageOp.step
  cases hSG : ctx.block.rules.stateGas with
  | none =>
    dsimp only [Jaune.MessageOp.Outcome.ofExcept]
    simp only [bind, Except.bind, pure, Except.pure, List.cons_append,
      state_pop_setStateStack, state_popToAddress_setStateStack, state_popToNat_setStateStack,
      setStateStack_memoryExpansionCost, setStateStack_accessedAddresses]
    cases ctx.block.rules.access <;> (
      simp only [addAccessedAddress_setStateStack, accessDelegation_setStateStack,
        setStateStack_account, setStateStack_gasLeft]
      rcases Jaune.ForkRules.accessDelegation ctx.block.rules _ wCallee.toAddress with
        ⟨disPrec, newCodeAddr, code, delCost, sDel⟩
      dsimp only
      rw [chargeGas_setStateStack, chargeGas_setStateStack]
      cases sDel.chargeGas _ with
      | error e => rcases e with ⟨r, t⟩; exact ⟨rfl, StateObsEq.of_setStateStack t _ _⟩
      | ok sChg =>
        dsimp only
        by_cases hDyn : (!ctx.isStatic ∨ wVal = 0)
        · simp only [Jaune.Except.assert, hDyn, ↓reduceIte, extendMemoryForAccesses_setStateStack, setStateStack_account]
          let sExt := sChg.extendMemoryForAccesses [⟨wInI.toNat, wInS.toNat⟩, ⟨wOutI.toNat, wOutS.toNat⟩]
          by_cases hBal : (sExt.account ctx.recipient).balance < wVal
          · simp only [sExt, hBal, ↓reduceIte]
            have hP := push_suffix_rel sExt.machine 0 loc' b₁ b₂ hEq
            unfold Jaune.Frame.State.push Jaune.Frame.State.liftMachine
            dsimp only [setStateStack_machine]
            cases hp1 : (setMachStack sExt.machine (loc' ++ b₁)).push 0 with
            | error e₁ =>
              rcases e₁ with ⟨r₁, m₁⟩
              cases hp2 : (setMachStack sExt.machine (loc' ++ b₂)).push 0 with
              | ok _ => rw [hp1, hp2] at hP; exact False.elim hP
              | error e₂ =>
                rcases e₂ with ⟨r₂, m₂⟩
                rw [hp1, hp2] at hP; rcases hP with ⟨rfl, rfl, rfl⟩
                exact ⟨rfl, StateObsEq.of_setStateStack sExt _ _⟩
            | ok m₁ =>
              cases hp2 : (setMachStack sExt.machine (loc' ++ b₂)).push 0 with
              | error _ => rw [hp1, hp2] at hP; exact False.elim hP
              | ok m₂ =>
                rw [hp1, hp2] at hP; rcases hP with ⟨rfl, rfl⟩
                exact ⟨0 :: loc', by simp, (sExt.withReturnData []).withGasLeft _, rfl, rfl⟩
          · simp only [sExt, hBal, ↓reduceIte]
            exact prepareCall_step_suffix ctx sExt _ wVal ctx.recipient wCallee.toAddress
              newCodeAddr true false wInI.toNat wInS.toNat wOutI.toNat wOutS.toNat code disPrec
              loc' b₁ b₂ hEq
        · simp only [Jaune.Except.assert, hDyn, ↓reduceIte]
          exact ⟨rfl, StateObsEq.of_setStateStack sChg _ _⟩)
  | some st =>
    dsimp only [Jaune.MessageOp.Outcome.ofExcept]
    simp only [bind, Except.bind, pure, Except.pure, List.cons_append,
      state_pop_setStateStack, state_popToAddress_setStateStack, state_popToNat_setStateStack,
      setStateStack_memoryExpansionCost, setStateStack_accessedAddresses, setStateStack_gasLeft,
      addAccessedAddress_setStateStack, recordAccountRead_setStateStack, delegationCost_setStateStack,
      gasLeft_addAccessedAddress, gasLeft_recordAccountRead]
    by_cases hDyn : (!ctx.isStatic ∨ wVal = 0)
    · simp only [Jaune.Except.assert, hDyn, ↓reduceIte]
      by_cases hG1 : ctx.block.rules.gas.accessCost wCallee.toAddress base.accessedAddresses +
          (if wVal = 0 then 0 else ctx.block.rules.gas.callValue) +
          base.memoryExpansionCost [⟨wInI.toNat, wInS.toNat⟩, ⟨wOutI.toNat, wOutS.toNat⟩] ≤ base.gasLeft
      · simp only [hG1, ↓reduceIte]
        rcases Jaune.ForkRules.delegationCost ctx.block.rules
          (base.addAccessedAddress wCallee.toAddress) wCallee.toAddress with ⟨disPrec, newCodeAddr, delCost⟩
        dsimp only
        by_cases hG2 : ctx.block.rules.gas.accessCost wCallee.toAddress base.accessedAddresses +
            (if wVal = 0 then 0 else ctx.block.rules.gas.callValue) + delCost +
            base.memoryExpansionCost [⟨wInI.toNat, wInS.toNat⟩, ⟨wOutI.toNat, wOutS.toNat⟩] ≤ base.gasLeft
        · simp only [hG2, ↓reduceIte, completeDelegationAccess_setStateStack]
          rcases Jaune.completeDelegationAccess
            (((base.addAccessedAddress wCallee.toAddress).recordAccountRead
              ctx.block.rules wCallee.toAddress).recordAccountRead
              ctx.block.rules newCodeAddr)
            disPrec newCodeAddr with ⟨code, sCA⟩
          dsimp only
          rw [chargeGas_setStateStack, chargeGas_setStateStack]
          cases sCA.chargeGas _ with
          | error e => rcases e with ⟨r, t⟩; exact ⟨rfl, StateObsEq.of_setStateStack t _ _⟩
          | ok sC1 =>
            dsimp only
            simp only [setStateStack_account]
            by_cases hNA : wVal ≠ 0 ∧ (sC1.account wCallee.toAddress).isEmpty
            · simp only [hNA.1, hNA.2, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
              rw [chargeStateGas_setStateStack, chargeStateGas_setStateStack]
              cases sC1.chargeStateGas st.newAccount with
              | error e => rcases e with ⟨r, t⟩; dsimp only; exact ⟨rfl, StateObsEq.of_setStateStack t _ _⟩
              | ok sC2 =>
                dsimp only
                simp only [setStateStack_gasLeft]
                rw [chargeGas_setStateStack, chargeGas_setStateStack]
                cases sC2.chargeGas _ with
                | error e => rcases e with ⟨r, t⟩; dsimp only; exact ⟨rfl, StateObsEq.of_setStateStack t _ _⟩
                | ok sC3 =>
                  dsimp only
                  exact prepareCallAmsterdam_step_suffix ctx st
                    ((sC3.drainStateGasReservoir.2).extendMemoryForAccesses
                      [⟨wInI.toNat, wInS.toNat⟩, ⟨wOutI.toNat, wOutS.toNat⟩])
                    _ sC3.drainStateGasReservoir.1 wVal ctx.recipient wCallee.toAddress
                    newCodeAddr true false wInI.toNat wInS.toNat wOutI.toNat wOutS.toNat code disPrec
                    _ _ loc' b₁ b₂ hEq
            · simp only [hNA, ↓reduceIte, setStateStack_gasLeft]
              rw [chargeGas_setStateStack, chargeGas_setStateStack]
              cases sC1.chargeGas _ with
              | error e => rcases e with ⟨r, t⟩; dsimp only; exact ⟨rfl, StateObsEq.of_setStateStack t _ _⟩
              | ok sC3 =>
                dsimp only
                exact prepareCallAmsterdam_step_suffix ctx st
                  ((sC3.drainStateGasReservoir.2).extendMemoryForAccesses
                    [⟨wInI.toNat, wInS.toNat⟩, ⟨wOutI.toNat, wOutS.toNat⟩])
                  _ sC3.drainStateGasReservoir.1 wVal ctx.recipient wCallee.toAddress
                  newCodeAddr true false wInI.toNat wInS.toNat wOutI.toNat wOutS.toNat code disPrec
                  _ _ loc' b₁ b₂ hEq
        · simp only [hG2, ↓reduceIte]
          exact ⟨rfl, StateObsEq.of_setStateStack _ _ _⟩
      · simp only [hG1, ↓reduceIte]
        exact ⟨rfl, StateObsEq.of_setStateStack base _ _⟩
    · simp only [Jaune.Except.assert, hDyn, ↓reduceIte]
      exact ⟨rfl, StateObsEq.of_setStateStack base _ _⟩

/-! ### `CREATE2`: the creation preflight never reads below the popped words -/

@[simp] theorem setStateStack_withGasLeft (base : Jaune.Frame.State) (stk : List Jaune.U256) (g : Nat) :
    (setStateStack base stk).withGasLeft g = setStateStack (base.withGasLeft g) stk := by
  rcases base with ⟨⟨_, _, _, _, _⟩, _, _, _⟩; rfl

@[simp] theorem setStateStack_withReturnData (base : Jaune.Frame.State) (stk : List Jaune.U256) (rd : Jaune.Bytes) :
    (setStateStack base stk).withReturnData rd = setStateStack (base.withReturnData rd) stk := by
  rcases base with ⟨⟨_, _, _, _, _⟩, _, _, _⟩; rfl

@[simp] theorem setStateStack_incrementNonce (base : Jaune.Frame.State) (stk : List Jaune.U256) (a : Jaune.Address) :
    (setStateStack base stk).incrementNonce a = setStateStack (base.incrementNonce a) stk := by
  rcases base with ⟨⟨_, _, _, _, _⟩, _, _, _⟩; rfl

@[simp] theorem setStateStack_memory (base : Jaune.Frame.State) (stk : List Jaune.U256) :
    (setStateStack base stk).memory = base.memory := rfl

private theorem create2PushZero_suffix (s : Jaune.Frame.State) (loc b₁ b₂ : List Jaune.U256)
    (hEq : b₁.length = b₂.length) :
    MsgOutcomeSuffixRel (loc.length + 1) b₁ b₂
      (Jaune.MessageOp.Outcome.ofExcept (do let t ← (setStateStack s (loc ++ b₁)).push 0; return .done (.ok t)))
      (Jaune.MessageOp.Outcome.ofExcept (do let t ← (setStateStack s (loc ++ b₂)).push 0; return .done (.ok t))) := by
  have hP := push_suffix_rel s.machine 0 loc b₁ b₂ hEq
  simp only [Jaune.MessageOp.Outcome.ofExcept, bind, Except.bind, pure, Except.pure]
  unfold Jaune.Frame.State.push Jaune.Frame.State.liftMachine
  dsimp only [setStateStack_machine]
  cases hp1 : (setMachStack s.machine (loc ++ b₁)).push 0 with
  | error e₁ =>
    rcases e₁ with ⟨r₁, m₁⟩
    cases hp2 : (setMachStack s.machine (loc ++ b₂)).push 0 with
    | ok _ => rw [hp1, hp2] at hP; exact False.elim hP
    | error e₂ =>
      rcases e₂ with ⟨r₂, m₂⟩
      rw [hp1, hp2] at hP; rcases hP with ⟨rfl, rfl, rfl⟩
      exact ⟨rfl, StateObsEq.of_setStateStack s _ _⟩
  | ok m₁ =>
    cases hp2 : (setMachStack s.machine (loc ++ b₂)).push 0 with
    | error _ => rw [hp1, hp2] at hP; exact False.elim hP
    | ok m₂ =>
      rw [hp1, hp2] at hP; rcases hP with ⟨rfl, rfl⟩
      exact ⟨0 :: loc, by simp, s, by rw [withMachine_setStateStack_mach], by rw [withMachine_setStateStack_mach]⟩

private theorem create2PushZero_suffix_match (s : Jaune.Frame.State) (loc b₁ b₂ : List Jaune.U256)
    (hEq : b₁.length = b₂.length) :
    MsgOutcomeSuffixRel (loc.length + 1) b₁ b₂
      (match (setStateStack s (loc ++ b₁)).push 0 with
        | .error err => Jaune.MessageOp.Outcome.done (.error err)
        | .ok v => Jaune.MessageOp.Outcome.done (.ok v))
      (match (setStateStack s (loc ++ b₂)).push 0 with
        | .error err => Jaune.MessageOp.Outcome.done (.error err)
        | .ok v => Jaune.MessageOp.Outcome.done (.ok v)) := by
  have h := create2PushZero_suffix s loc b₁ b₂ hEq
  simp only [Jaune.MessageOp.Outcome.ofExcept, bind, Except.bind, pure, Except.pure] at h
  revert h
  cases (setStateStack s (loc ++ b₁)).push 0 <;> cases (setStateStack s (loc ++ b₂)).push 0 <;> exact id

theorem prepareCreate_step_suffix (ctx : Jaune.CallContext) (base : Jaune.Frame.State)
    (endow : Jaune.U256) (newAddr : Jaune.Address) (mi ms : Nat)
    (loc b₁ b₂ : List Jaune.U256) (hEq : b₁.length = b₂.length) :
    MsgOutcomeSuffixRel (loc.length + 1) b₁ b₂
      (Jaune.prepareCreate.step ctx (setStateStack base (loc ++ b₁)) endow newAddr mi ms)
      (Jaune.prepareCreate.step ctx (setStateStack base (loc ++ b₂)) endow newAddr mi ms) := by
  unfold Jaune.prepareCreate.step
  simp only [setStateStack_memory, Jaune.MessageOp.Outcome.ofExcept, bind, Except.bind, pure, Except.pure,
    setStateStack_gasLeft, setStateStack_withGasLeft, setStateStack_withReturnData, setStateStack_account,
    setStateStack_incrementNonce, addAccessedAddress_setStateStack, Jaune.Frame.State.assertDynamic]
  by_cases hA : (ctx.block.rules.creation.initCodeLimit = true → ms ≤ ctx.block.rules.code.maxInitCodeSize)
  · simp only [Jaune.Except.assert, eq_true hA, ↓reduceIte]
    by_cases hS : ctx.isStatic = true
    · simp only [hS, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact ⟨rfl, StateObsEq.of_setStateStack _ _ _⟩
    · simp only [hS, Bool.not_false, ↓reduceIte]
      generalize (base.withGasLeft (base.gasLeft - Jaune.except64th base.gasLeft)).withReturnData [] = s1
      by_cases hB : (s1.account ctx.recipient).balance < endow ∨ (s1.account ctx.recipient).nonce = Jaune.UInt64.max ∨
          ctx.depthLeft = 0
      · simp only [eq_true hB, ↓reduceIte]
        exact create2PushZero_suffix _ loc b₁ b₂ hEq
      · simp only [eq_false hB, ↓reduceIte]
        generalize (s1.incrementNonce ctx.recipient).addAccessedAddress newAddr = s2
        by_cases hC : (s2.account newAddr).nonce ≠ 0 ∨ (s2.account newAddr).code.size ≠ 0
        · simp only [eq_true hC, ↓reduceIte]
          exact create2PushZero_suffix _ loc b₁ b₂ hEq
        · simp only [eq_false hC, ↓reduceIte]
          exact ⟨rfl, rfl, loc, rfl, s2, rfl, rfl⟩
  · simp only [Jaune.Except.assert, eq_false hA, ↓reduceIte]
    exact ⟨rfl, StateObsEq.of_setStateStack _ _ _⟩

@[simp] theorem withholdCreateGas_setStateStack (base : Jaune.Frame.State) (stk : List Jaune.U256) :
    (setStateStack base stk).withholdCreateGas =
      (base.withholdCreateGas.1, setStateStack base.withholdCreateGas.2 stk) := by
  rcases base with ⟨⟨_, _, _, _, _⟩, _, _, _⟩; rfl

@[simp] theorem setMachStack_withholdCreateGas (m : Jaune.Machine) (stk : List Jaune.U256) :
    (setMachStack m stk).withholdCreateGas = (m.withholdCreateGas.1, setMachStack m.withholdCreateGas.2 stk) := by
  rcases m with ⟨_, _, _, _, _⟩; rfl

@[simp] theorem setMachStack_drainStateGasReservoir (m : Jaune.Machine) (stk : List Jaune.U256) :
    (setMachStack m stk).drainStateGasReservoir =
      (m.drainStateGasReservoir.1, setMachStack m.drainStateGasReservoir.2 stk) := by
  rcases m with ⟨_, _, _, _, _⟩; rfl

theorem prepareCreateAmsterdam_step_suffix (ctx : Jaune.CallContext) (st : Jaune.StateGasRules)
    (base : Jaune.Frame.State) (endow : Jaune.U256) (newAddr : Jaune.Address) (mi ms : Nat)
    (loc b₁ b₂ : List Jaune.U256) (hEq : b₁.length = b₂.length) :
    MsgOutcomeSuffixRel (loc.length + 1) b₁ b₂
      (Jaune.prepareCreateAmsterdam.step ctx st (setStateStack base (loc ++ b₁)) endow newAddr mi ms)
      (Jaune.prepareCreateAmsterdam.step ctx st (setStateStack base (loc ++ b₂)) endow newAddr mi ms) := by
  unfold Jaune.prepareCreateAmsterdam.step
  simp only [setStateStack_memory, Jaune.MessageOp.Outcome.ofExcept, bind, Except.bind, pure, Except.pure,
    setStateStack_withReturnData, setStateStack_account, recordAccountRead_setStateStack,
    addAccessedAddress_setStateStack]
  generalize (base.withReturnData []).recordAccountRead ctx.block.rules ctx.recipient = s1
  by_cases hB : (s1.account ctx.recipient).balance < endow ∨ (s1.account ctx.recipient).nonce = Jaune.UInt64.max ∨
      ctx.depthLeft = 0
  · simp only [eq_true hB, ↓reduceIte]
    exact create2PushZero_suffix _ loc b₁ b₂ hEq
  · simp only [eq_false hB, ↓reduceIte]
    generalize (s1.addAccessedAddress newAddr).recordAccountRead ctx.block.rules newAddr = s2
    have hFold : ∀ (t : Jaune.Frame.State) (stk : List Jaune.U256),
        (setStateStack t stk).withMachine (setStateStack t stk).machine.withholdCreateGas.2 =
          setStateStack (t.withMachine t.machine.withholdCreateGas.2) stk := by
      intro t stk; rcases t with ⟨⟨_, _, _, _, _⟩, _, _, _⟩; rfl
    have hFold2 : ∀ (t : Jaune.Frame.State) (stk : List Jaune.U256),
        (setStateStack t stk).withMachine (setStateStack t stk).machine.drainStateGasReservoir.2 =
          setStateStack (t.withMachine t.machine.drainStateGasReservoir.2) stk := by
      intro t stk; rcases t with ⟨⟨_, _, _, _, _⟩, _, _, _⟩; rfl
    have hDr : ∀ (t : Jaune.Frame.State) (stk : List Jaune.U256),
        (setStateStack t stk).machine.drainStateGasReservoir.1 = t.machine.drainStateGasReservoir.1 := by
      intro t stk; rcases t with ⟨⟨_, _, _, _, _⟩, _, _, _⟩; rfl
    have hWh : ∀ (t : Jaune.Frame.State) (stk : List Jaune.U256),
        (setStateStack t stk).machine.withholdCreateGas.1 = t.machine.withholdCreateGas.1 := by
      intro t stk; rcases t with ⟨⟨_, _, _, _, _⟩, _, _, _⟩; rfl
    by_cases hNA : (s2.account newAddr).isEmpty = true
    · simp only [hNA, ↓reduceIte]
      rw [chargeStateGas_setStateStack, chargeStateGas_setStateStack]
      cases hc : s2.chargeStateGas st.newAccount with
      | error e =>
        rcases e with ⟨r, t⟩
        exact ⟨rfl, StateObsEq.of_setStateStack _ _ _⟩
      | ok t =>
        dsimp only
        simp only [hFold, hFold2, hDr, hWh, setStateStack_account, setStateStack_incrementNonce]
        by_cases hC : ((t.withMachine t.machine.withholdCreateGas.2).account newAddr).nonce ≠ 0 ∨
            ((t.withMachine t.machine.withholdCreateGas.2).account newAddr).code.size ≠ 0
        · simp only [eq_true hC, ↓reduceIte]
          exact create2PushZero_suffix ((t.withMachine t.machine.withholdCreateGas.2).incrementNonce ctx.recipient) loc b₁ b₂ hEq
        · simp only [eq_false hC, ↓reduceIte]
          exact ⟨rfl, rfl, loc, rfl, _, rfl, rfl⟩
    · have hNA' : (s2.account newAddr).isEmpty = false := by simpa using hNA
      simp only [hNA', Bool.false_eq_true, ↓reduceIte]
      simp only [hFold, hFold2, hDr, hWh, setStateStack_account, setStateStack_incrementNonce]
      by_cases hC : ((s2.withMachine s2.machine.withholdCreateGas.2).account newAddr).nonce ≠ 0 ∨
          ((s2.withMachine s2.machine.withholdCreateGas.2).account newAddr).code.size ≠ 0
      · simp only [eq_true hC, ↓reduceIte]
        exact create2PushZero_suffix ((s2.withMachine s2.machine.withholdCreateGas.2).incrementNonce ctx.recipient) loc b₁ b₂ hEq
      · simp only [eq_false hC, ↓reduceIte]
        exact ⟨rfl, rfl, loc, rfl, _, rfl, rfl⟩

/-- `MessageOp.step` for `.create2` preserves `MsgOutcomeSuffixRel`. -/
theorem messageOp_create2_suffix (ctx : Jaune.CallContext) (base : Jaune.Frame.State)
    (loc b₁ b₂ : List Jaune.U256) (hNeed : 4 ≤ loc.length) (hEq : b₁.length = b₂.length) :
    MsgOutcomeSuffixRel (loc.length - 4 + 1) b₁ b₂
      (Jaune.MessageOp.step ctx (setStateStack base (loc ++ b₁)) .create2)
      (Jaune.MessageOp.step ctx (setStateStack base (loc ++ b₂)) .create2) := by
  rcases loc with _ | ⟨wVal, _ | ⟨wOff, _ | ⟨wSz, _ | ⟨wSalt, loc'⟩⟩⟩⟩
  all_goals try (simp at hNeed)
  have hLenEq : (wVal :: wOff :: wSz :: wSalt :: loc').length - 4 + 1 = loc'.length + 1 := by simp
  rw [hLenEq]
  unfold Jaune.MessageOp.step
  by_cases hC2 : ctx.block.rules.opcodes.create2 = true
  · simp only [hC2, ↓reduceIte]
    cases hSG : ctx.block.rules.stateGas with
    | none =>
      dsimp only [Jaune.MessageOp.Outcome.ofExcept]
      simp only [bind, Except.bind, pure, Except.pure, List.cons_append, state_pop_setStateStack,
        state_popToNat_setStateStack, setStateStack_memoryExpansionCost]
      rw [chargeGas_setStateStack, chargeGas_setStateStack]
      cases base.chargeGas _ with
      | error e => rcases e with ⟨r, t⟩; exact ⟨rfl, StateObsEq.of_setStateStack t _ _⟩
      | ok sChg =>
        dsimp only
        simp only [extendMemoryForAccesses_setStateStack, setStateStack_memory]
        exact prepareCreate_step_suffix ctx _ _ _ _ _ loc' b₁ b₂ hEq
    | some st =>
      dsimp only [Jaune.MessageOp.Outcome.ofExcept]
      simp only [bind, Except.bind, pure, Except.pure, List.cons_append, state_pop_setStateStack,
        state_popToNat_setStateStack, setStateStack_memoryExpansionCost, Jaune.Frame.State.assertDynamic]
      by_cases hS : ctx.isStatic = true
      · simp only [Jaune.Except.assert, hS, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact ⟨rfl, StateObsEq.of_setStateStack _ _ _⟩
      · simp only [Jaune.Except.assert, hS, Bool.not_false, ↓reduceIte]
        rw [chargeGas_setStateStack, chargeGas_setStateStack]
        cases base.chargeGas _ with
        | error e => rcases e with ⟨r, t⟩; exact ⟨rfl, StateObsEq.of_setStateStack t _ _⟩
        | ok sChg =>
          dsimp only
          by_cases hM : wSz.toNat ≤ ctx.block.rules.code.maxInitCodeSize
          · simp only [hM, ↓reduceIte, extendMemoryForAccesses_setStateStack, setStateStack_memory]
            exact prepareCreateAmsterdam_step_suffix ctx st _ _ _ _ _ loc' b₁ b₂ hEq
          · simp only [hM, ↓reduceIte]
            exact ⟨rfl, StateObsEq.of_setStateStack _ _ _⟩
  · simp only [hC2, Bool.false_eq_true, ↓reduceIte]
    exact ⟨rfl, StateObsEq.of_setStateStack _ _ _⟩

/-- `MessageOp.step` for `.staticcall` preserves `MsgOutcomeSuffixRel`. -/
theorem messageOp_staticcall_suffix (ctx : Jaune.CallContext) (base : Jaune.Frame.State)
    (loc b₁ b₂ : List Jaune.U256) (hNeed : 6 ≤ loc.length) (hEq : b₁.length = b₂.length) :
    MsgOutcomeSuffixRel (loc.length - 6 + 1) b₁ b₂
      (Jaune.MessageOp.step ctx (setStateStack base (loc ++ b₁)) .staticcall)
      (Jaune.MessageOp.step ctx (setStateStack base (loc ++ b₂)) .staticcall) := by
  rcases loc with _ | ⟨wGas, _ | ⟨wTarget, _ | ⟨wInI, _ | ⟨wInS, _ | ⟨wOutI, _ | ⟨wOutS, loc'⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hNeed)
  have hLenEq : (wGas :: wTarget :: wInI :: wInS :: wOutI :: wOutS :: loc').length - 6 + 1 =
      loc'.length + 1 := by simp
  rw [hLenEq]
  unfold Jaune.MessageOp.step
  cases hSG : ctx.block.rules.stateGas with
  | none =>
    dsimp only [Jaune.MessageOp.Outcome.ofExcept]
    simp only [bind, Except.bind, pure, Except.pure, List.cons_append,
      state_pop_setStateStack, state_popToAddress_setStateStack, state_popToNat_setStateStack,
      setStateStack_memoryExpansionCost, setStateStack_accessedAddresses]
    cases ctx.block.rules.access <;> (
      simp only [addAccessedAddress_setStateStack, accessDelegation_setStateStack, setStateStack_gasLeft]
      rcases Jaune.ForkRules.accessDelegation ctx.block.rules _ wTarget.toAddress with
        ⟨disPrec, newCodeAddr, code, delCost, sDel⟩
      dsimp only
      rw [chargeGas_setStateStack, chargeGas_setStateStack]
      cases sDel.chargeGas _ with
      | error e => rcases e with ⟨r, t⟩; exact ⟨rfl, StateObsEq.of_setStateStack t _ _⟩
      | ok sChg =>
        dsimp only
        simp only [extendMemoryForAccesses_setStateStack]
        exact prepareCall_step_suffix ctx
          (sChg.extendMemoryForAccesses [⟨wInI.toNat, wInS.toNat⟩, ⟨wOutI.toNat, wOutS.toNat⟩])
          _ 0 ctx.recipient wTarget.toAddress newCodeAddr true true
          wInI.toNat wInS.toNat wOutI.toNat wOutS.toNat code disPrec loc' b₁ b₂ hEq)
  | some st =>
    dsimp only [Jaune.MessageOp.Outcome.ofExcept]
    simp only [bind, Except.bind, pure, Except.pure, List.cons_append,
      state_pop_setStateStack, state_popToAddress_setStateStack, state_popToNat_setStateStack,
      setStateStack_memoryExpansionCost, setStateStack_accessedAddresses, setStateStack_gasLeft,
      addAccessedAddress_setStateStack, recordAccountRead_setStateStack, delegationCost_setStateStack,
      gasLeft_addAccessedAddress, gasLeft_recordAccountRead]
    by_cases hG1 : ctx.block.rules.gas.accessCost wTarget.toAddress base.accessedAddresses +
        base.memoryExpansionCost [⟨wInI.toNat, wInS.toNat⟩, ⟨wOutI.toNat, wOutS.toNat⟩] ≤ base.gasLeft
    · simp only [Jaune.Except.assert, hG1, ↓reduceIte]
      rcases Jaune.ForkRules.delegationCost ctx.block.rules
        (base.addAccessedAddress wTarget.toAddress) wTarget.toAddress with ⟨disPrec, newCodeAddr, delCost⟩
      dsimp only
      by_cases hG2 : ctx.block.rules.gas.accessCost wTarget.toAddress base.accessedAddresses +
          0 + delCost + base.memoryExpansionCost [⟨wInI.toNat, wInS.toNat⟩, ⟨wOutI.toNat, wOutS.toNat⟩] ≤ base.gasLeft
      · simp only [hG2, ↓reduceIte, completeDelegationAccess_setStateStack]
        rcases Jaune.completeDelegationAccess
          (((base.addAccessedAddress wTarget.toAddress).recordAccountRead
            ctx.block.rules wTarget.toAddress).recordAccountRead
            ctx.block.rules newCodeAddr)
          disPrec newCodeAddr with ⟨code, sCA⟩
        simp only [setStateStack_gasLeft]
        rw [chargeGas_setStateStack, chargeGas_setStateStack]
        cases sCA.chargeGas _ with
        | error e => rcases e with ⟨r, t⟩; exact ⟨rfl, StateObsEq.of_setStateStack t _ _⟩
        | ok sC1 =>
          dsimp only
          exact prepareCallAmsterdam_step_suffix ctx st
            ((sC1.drainStateGasReservoir.2).extendMemoryForAccesses
              [⟨wInI.toNat, wInS.toNat⟩, ⟨wOutI.toNat, wOutS.toNat⟩])
            _ sC1.drainStateGasReservoir.1 0 ctx.recipient wTarget.toAddress
            newCodeAddr true true wInI.toNat wInS.toNat wOutI.toNat wOutS.toNat code disPrec
            false false loc' b₁ b₂ hEq
      · simp only [hG2, ↓reduceIte]
        exact ⟨rfl, StateObsEq.of_setStateStack _ _ _⟩
    · simp only [Jaune.Except.assert, hG1, ↓reduceIte]
      exact ⟨rfl, StateObsEq.of_setStateStack base _ _⟩

/-! ## 5. Master `PrimOp`, `HaltOp`, and Glue-Step Suffix Theorems -/

/-- Execute one `Jaune.NextOp` at program counter `pc`, matching `runNextOpJaune` at `pc = 0`. -/
def runNextOpAt (pc : Nat) (ctx : Jaune.CallContext) (s : Jaune.Frame.State) (n : Jaune.NextOp) :
    StmtResult :=
  match Jaune.NextOp.step ⟨pc, ctx, s⟩ n with
  | .exit e => .halt (.ok e)
  | .next _ s' => .cont s'
  | .spawn child pending _ =>
    let res : Except Jaune.Fault Jaune.Frame.Result :=
      match Jaune.enter child with
      | .done result => result
      | .run cr => Jaune.Frame.run cr >>= Jaune.settle child
    match Jaune.resumeCaller ctx.block.rules child pending res with
    | .error out => .halt out
    | .ok s' => .cont s'

@[simp] theorem runNextOpAt_zero (ctx : Jaune.CallContext) (s : Jaune.Frame.State) (n : Jaune.NextOp) :
    runNextOpAt 0 ctx s n = runNextOpJaune ctx s n := rfl

private theorem stmtResult_of_haltStep {hNext : Nat} {b₁ b₂ : List Jaune.U256} {pc₁ pc₂ : Nat}
    {r₁ r₂ : Except (Jaune.ExceptionalHalt × Jaune.Frame.State) Jaune.Frame.State}
    (h : HaltStepSuffixRel hNext b₁ b₂ r₁ r₂)
    (k₁ k₂ : Jaune.Frame → Jaune.Pending → Nat → StmtResult) :
    match (match Jaune.Step.ofHalt pc₁ r₁ with | .exit e => StmtResult.halt (.ok e) | .next _ s' => .cont s' | .spawn c p n => k₁ c p n),
          (match Jaune.Step.ofHalt pc₂ r₂ with | .exit e => StmtResult.halt (.ok e) | .next _ s' => .cont s' | .spawn c p n => k₂ c p n) with
    | .halt out₁, .halt out₂ => ExitObsEq out₁ out₂
    | .cont t₁, .cont t₂ => ∃ loc', loc'.length = hNext ∧ StateSuffixRel loc' b₁ b₂ t₁ t₂
    | _, _ => False := by
  cases r₁ with
  | error e₁ =>
    rcases e₁ with ⟨h₁, s₁⟩
    cases r₂ with
    | ok _ => exact False.elim h
    | error e₂ =>
      rcases e₂ with ⟨h₂, s₂⟩
      rcases h with ⟨rfl, hObs⟩
      exact ⟨rfl, hObs⟩
  | ok s₁ =>
    cases r₂ with
    | error _ => exact False.elim h
    | ok s₂ => exact h

/-- **Master `PrimOp` Stack-Suffix & PC-Independence Theorem:**
    Executing `n` (decoded from a statically valid `p : PrimOp`) at ANY `pc` on `loc ++ b₁`
    vs `runNextOpJaune` at `pc = 0` on `loc ++ b₂` (with `b₁.length = b₂.length`) either both halt
    with `ExitObsEq` or both continue with `StateSuffixRel` at the exact static height `hNext`. -/
theorem jaune_primOp_runNextOp_suffix (pc : Nat) (ctx : Jaune.CallContext) (p : PrimOp)
    (n : Jaune.NextOp) (base : Jaune.Frame.State) (loc b₁ b₂ : List Jaune.U256) (hNext : Nat)
    (hStep : primOpStepStack p loc.length = .ok hNext)
    (hDec : primOpToNextOp p = some n) (hEq : b₁.length = b₂.length) :
    match runNextOpAt pc ctx (setStateStack base (loc ++ b₁)) n,
          runNextOpJaune ctx (setStateStack base (loc ++ b₂)) n with
    | .halt out₁, .halt out₂ => ExitObsEq out₁ out₂
    | .cont t₁, .cont t₂ => ∃ loc', loc'.length = hNext ∧ StateSuffixRel loc' b₁ b₂ t₁ t₂
    | _, _ => False := by
  cases p with
  | pushBytes bs =>
    by_cases hLen : 1 ≤ bs.length ∧ bs.length ≤ 32
    · dsimp only [primOpToNextOp] at hDec
      rw [dite_eq_left hLen] at hDec
      injection hDec with hDec; subst hDec
      simp only [primOpStepStack, hLen.1, hLen.2, decide_true, Bool.and_self, ↓reduceIte,
        Except.ok.injEq] at hStep
      subst hStep
      unfold runNextOpAt runNextOpJaune Jaune.NextOp.step Jaune.Family.step
      have hPcIrr : (Jaune.NextOp.pushRow bs).step ctx.block.rules.opcodes ⟨pc, ctx⟩ =
          (Jaune.NextOp.pushRow bs).step ctx.block.rules.opcodes ⟨0, ctx⟩ := by
        funext m; exact wordRow_step_pc_irrel _ _ pc 0 ctx m (fun _ _ _ _ => rfl)
      have hW := wordRow_step_suffix (Jaune.NextOp.pushRow bs) ctx.block.rules.opcodes
        ⟨0, ctx⟩ base.machine loc b₁ b₂ (by simp [Jaune.NextOp.pushRow]) hEq
      have hL := liftMachine_suffix base hW
      dsimp only [Jaune.NextOp.pushRow, Nat.sub_zero] at hL
      have hSt : HaltStepSuffixRel (loc.length + 1) b₁ b₂
          ((setStateStack base (loc ++ b₁)).liftMachine ((Jaune.NextOp.pushRow bs).step ctx.block.rules.opcodes ⟨pc, ctx⟩))
          ((setStateStack base (loc ++ b₂)).liftMachine ((Jaune.NextOp.pushRow bs).step ctx.block.rules.opcodes ⟨0, ctx⟩)) := by
        rw [hPcIrr]; exact hL
      exact stmtResult_of_haltStep hSt _ _
    · simp only [primOpToNextOp, hLen, ↓reduceDIte] at hDec; cases hDec
  | coreOp op =>
    have hSpecAll := allowedCoreOp_spec_matches op
    dsimp only [primOpStepStack] at hStep
    cases hSp : coreOpStackSpec op with
    | none => rw [hSp] at hStep; cases hStep
    | some spec =>
      rw [hSp] at hStep hSpecAll
      rcases spec with ⟨pops, pushes, reqDepth⟩
      by_cases hUnd : (loc.length < reqDepth || loc.length < pops) = true
      · simp only [hUnd, ↓reduceIte] at hStep; cases hStep
      · simp only [hUnd, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hStep
        have hGeReq : reqDepth ≤ loc.length := by
          have : ¬ (loc.length < reqDepth ∨ loc.length < pops) := by
            simpa [Bool.or_eq_true, decide_eq_true_eq] using hUnd
          omega
        have hGePops : pops ≤ loc.length := by
          have : ¬ (loc.length < reqDepth ∨ loc.length < pops) := by
            simpa [Bool.or_eq_true, decide_eq_true_eq] using hUnd
          omega
        subst hStep
        by_cases h5f : op == 0x5f
        · have hop : op = 0x5f := beq_iff_eq.mp h5f
          subst hop
          simp only [beq_self_eq_true, ↓reduceIte, Prod.mk.injEq, beq_iff_eq] at hSpecAll
          rcases hSpecAll with ⟨rfl, rfl, rfl⟩
          simp only [primOpToNextOp, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hDec
          subst hDec
          unfold runNextOpAt runNextOpJaune Jaune.NextOp.step Jaune.Family.step
          have hPcIrr : (Jaune.NextOp.pushRow []).step ctx.block.rules.opcodes ⟨pc, ctx⟩ =
              (Jaune.NextOp.pushRow []).step ctx.block.rules.opcodes ⟨0, ctx⟩ := by
            funext m; exact wordRow_step_pc_irrel _ _ pc 0 ctx m (fun _ _ _ _ => rfl)
          have hW := wordRow_step_suffix (Jaune.NextOp.pushRow []) ctx.block.rules.opcodes
            ⟨0, ctx⟩ base.machine loc b₁ b₂ (by simp [Jaune.NextOp.pushRow]) hEq
          have hL := liftMachine_suffix base hW
          dsimp only [Jaune.NextOp.pushRow, Nat.sub_zero] at hL
          have hSt : HaltStepSuffixRel (loc.length + 1) b₁ b₂
              ((setStateStack base (loc ++ b₁)).liftMachine ((Jaune.NextOp.pushRow []).step ctx.block.rules.opcodes ⟨pc, ctx⟩))
              ((setStateStack base (loc ++ b₂)).liftMachine ((Jaune.NextOp.pushRow []).step ctx.block.rules.opcodes ⟨0, ctx⟩)) := by
            rw [hPcIrr]; exact hL
          exact stmtResult_of_haltStep hSt _ _
        · simp only [h5f, Bool.false_eq_true, ↓reduceIte] at hSpecAll
          have hAllow : isAllowedCoreOp op = true := by unfold isAllowedCoreOp; simp [hSp]
          simp only [primOpToNextOp, h5f, Bool.false_eq_true, ↓reduceIte, hAllow] at hDec
          cases hCls : Jaune.UInt8.toOpClass op with
          | plain =>
            rw [hCls] at hDec hSpecAll
            cases hPl : Jaune.UInt8.toPlainOp op with
            | none => rw [hPl] at hDec; cases hDec
            | some po =>
              rw [hPl] at hDec hSpecAll
              simp only [Option.map_some, Option.some.injEq] at hDec; subst hDec
              simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hSpecAll
              rcases hSpecAll with ⟨hNePc, hFamEq⟩
              unfold runNextOpAt runNextOpJaune Jaune.NextOp.step
              dsimp only
              have hPcIrr : Jaune.PlainOp.step ⟨pc, ctx, setStateStack base (loc ++ b₁)⟩ po =
                  Jaune.PlainOp.step ⟨0, ctx, setStateStack base (loc ++ b₁)⟩ po :=
                plainOp_stepCore_pc_irrel po hNePc pc 0 ctx _
              rw [hPcIrr]
              have hFamHalt : HaltStepSuffixRel (loc.length - pops + pushes) b₁ b₂
                  (Jaune.PlainOp.step ⟨0, ctx, setStateStack base (loc ++ b₁)⟩ po)
                  (Jaune.PlainOp.step ⟨0, ctx, setStateStack base (loc ++ b₂)⟩ po) := by
                unfold Jaune.PlainOp.step Jaune.PlainOp.stepCore Jaune.Family.step
                dsimp only
                cases hF : Jaune.PlainOp.family po with
                | word row =>
                  rw [hF] at hFamEq; simp only [familyStackSpec, Option.some.injEq, Prod.mk.injEq] at hFamEq
                  rcases hFamEq with ⟨rfl, rfl, rfl⟩
                  exact liftMachine_suffix base (wordRow_step_suffix row ctx.block.rules.opcodes ⟨0, ctx⟩ base.machine loc b₁ b₂ hGePops hEq)
                | shuffle row =>
                  rw [hF] at hFamEq
                  cases hS : row.shuffle with
                  | none => simp [familyStackSpec, hS] at hFamEq
                  | some sh =>
                    cases sh with
                    | dup k =>
                      simp only [familyStackSpec, hS, Option.some.injEq, Prod.mk.injEq] at hFamEq
                      rcases hFamEq with ⟨rfl, rfl, rfl⟩
                      exact liftMachine_suffix base (shuffleRow_dup_suffix row k hS ctx.block.rules.opcodes base.machine loc b₁ b₂ (by omega) hEq)
                    | swap k =>
                      simp only [familyStackSpec, hS, Option.some.injEq, Prod.mk.injEq] at hFamEq
                      rcases hFamEq with ⟨rfl, rfl, rfl⟩
                      simpa only [Nat.sub_zero, Nat.add_zero] using
                        liftMachine_suffix base (shuffleRow_swap_suffix row k hS ctx.block.rules.opcodes base.machine loc b₁ b₂ (by omega))
                    | exchange _ _ => simp [familyStackSpec, hS] at hFamEq
                | memory row =>
                  rw [hF] at hFamEq; simp only [familyStackSpec, Option.some.injEq, Prod.mk.injEq] at hFamEq
                  rcases hFamEq with ⟨rfl, rfl, rfl⟩
                  exact liftMachine_suffix base (memoryRow_step_suffix row ctx.block.rules.opcodes ctx base.machine loc b₁ b₂ hGePops hEq)
                | log row =>
                  rw [hF] at hFamEq; simp only [familyStackSpec, Option.some.injEq, Prod.mk.injEq] at hFamEq
                  rcases hFamEq with ⟨rfl, rfl, rfl⟩
                  simpa only [Nat.add_zero, setStateStack_machine] using logRow_step_suffix row ctx base loc b₁ b₂ hGePops
                | read row =>
                  rw [hF] at hFamEq; simp only [familyStackSpec, Option.some.injEq, Prod.mk.injEq] at hFamEq
                  rcases hFamEq with ⟨rfl, rfl, rfl⟩
                  exact readRow_step_suffix row ctx.block.rules ctx base loc b₁ b₂ hGePops hEq
                | store kind =>
                  rw [hF] at hFamEq; simp only [familyStackSpec, Option.some.injEq, Prod.mk.injEq] at hFamEq
                  rcases hFamEq with ⟨rfl, rfl, rfl⟩
                  cases kind with
                  | persistent =>
                    have hSV : ∀ stk, (setStateStack base stk).slotView ctx.recipient ctx.tx.originalState =
                        base.slotView ctx.recipient ctx.tx.originalState := fun _ => rfl
                    rw [hSV, hSV]
                    simpa only [Nat.add_zero] using sstoreRow_step_suffix ctx.block.rules ctx base loc b₁ b₂ hGePops
                  | transient => simpa only [Nat.add_zero] using tstoreRow_step_suffix ctx.block.rules ctx base loc b₁ b₂ hGePops
              exact stmtResult_of_haltStep hFamHalt _ _
          | message =>
            rw [hCls] at hDec hSpecAll
            cases hMsg : Jaune.UInt8.toMessageOp op with
            | none => rw [hMsg] at hDec; cases hDec
            | some mo =>
              rw [hMsg] at hDec hSpecAll
              simp only [Option.map_some, Option.some.injEq] at hDec; subst hDec
              have hOut : MsgOutcomeSuffixRel (loc.length - pops + pushes) b₁ b₂
                  (Jaune.MessageOp.step ctx (setStateStack base (loc ++ b₁)) mo)
                  (Jaune.MessageOp.step ctx (setStateStack base (loc ++ b₂)) mo) := by
                cases mo with
                | call =>
                  simp only [beq_iff_eq, Prod.mk.injEq] at hSpecAll
                  rcases hSpecAll with ⟨rfl, rfl, rfl⟩
                  exact messageOp_call_suffix ctx base loc b₁ b₂ hGePops hEq
                | staticcall =>
                  simp only [beq_iff_eq, Prod.mk.injEq] at hSpecAll
                  rcases hSpecAll with ⟨rfl, rfl, rfl⟩
                  exact messageOp_staticcall_suffix ctx base loc b₁ b₂ hGePops hEq
                | create => cases hSpecAll
                | create2 =>
                  simp only [beq_iff_eq, Prod.mk.injEq] at hSpecAll
                  rcases hSpecAll with ⟨rfl, rfl, rfl⟩
                  exact messageOp_create2_suffix ctx base loc b₁ b₂ hGePops hEq
                | callcode => cases hSpecAll
                | delegatecall => cases hSpecAll
              unfold runNextOpAt runNextOpJaune Jaune.NextOp.step
              dsimp only
              cases hM1 : Jaune.MessageOp.step ctx (setStateStack base (loc ++ b₁)) mo with
              | done r₁ =>
                cases hM2 : Jaune.MessageOp.step ctx (setStateStack base (loc ++ b₂)) mo with
                | spawn _ _ => rw [hM1, hM2] at hOut; exact False.elim hOut
                | done r₂ =>
                  rw [hM1, hM2] at hOut
                  exact stmtResult_of_haltStep hOut _ _
              | spawn c₁ p₁ =>
                cases hM2 : Jaune.MessageOp.step ctx (setStateStack base (loc ++ b₂)) mo with
                | done _ => rw [hM1, hM2] at hOut; exact False.elim hOut
                | spawn c₂ p₂ =>
                  rw [hM1, hM2] at hOut
                  rcases hOut with ⟨hMsgEq, rfl, loc', hLen', cpBase, hCp1, hCp2⟩
                  rcases c₁ with ⟨msg₁, cp₁⟩
                  rcases c₂ with ⟨msg₂, cp₂⟩
                  dsimp only at hMsgEq hCp1 hCp2
                  subst hMsgEq; subst hCp1; subst hCp2
                  dsimp only [Jaune.MessageOp.Outcome.toStep]
                  simp only [enter_setStateStack]
                  have hDone : ∀ (childRes : Except Jaune.Fault Jaune.Frame.Result),
                      match (match Jaune.resumeCaller ctx.block.rules ⟨msg₁, setStateStack cpBase (loc' ++ b₁)⟩ p₁ childRes with
                             | .error out => StmtResult.halt out | .ok s' => .cont s'),
                            (match Jaune.resumeCaller ctx.block.rules ⟨msg₁, setStateStack cpBase (loc' ++ b₂)⟩ p₁ childRes with
                             | .error out => StmtResult.halt out | .ok s' => .cont s') with
                      | .halt out₁, .halt out₂ => ExitObsEq out₁ out₂
                      | .cont t₁, .cont t₂ =>
                          ∃ loc'', loc''.length = loc.length - pops + pushes ∧ StateSuffixRel loc'' b₁ b₂ t₁ t₂
                      | _, _ => False := by
                    intro childRes
                    have hRC := resumeCaller_suffix ctx.block.rules msg₁ p₁ childRes cpBase loc' b₁ b₂ hEq
                    cases hrc1 : Jaune.resumeCaller ctx.block.rules ⟨msg₁, setStateStack cpBase (loc' ++ b₁)⟩ p₁ childRes with
                    | error out₁ =>
                      cases hrc2 : Jaune.resumeCaller ctx.block.rules ⟨msg₁, setStateStack cpBase (loc' ++ b₂)⟩ p₁ childRes with
                      | ok _ => rw [hrc1, hrc2] at hRC; exact False.elim hRC
                      | error out₂ => rw [hrc1, hrc2] at hRC; dsimp only at hRC ⊢; exact hRC
                    | ok t₁ =>
                      cases hrc2 : Jaune.resumeCaller ctx.block.rules ⟨msg₁, setStateStack cpBase (loc' ++ b₂)⟩ p₁ childRes with
                      | error _ => rw [hrc1, hrc2] at hRC; exact False.elim hRC
                      | ok t₂ =>
                        rw [hrc1, hrc2] at hRC
                        dsimp only at hRC ⊢
                        rcases hRC with ⟨loc'', hLen'', hRel''⟩
                        exact ⟨loc'', by omega, hRel''⟩
                  cases Jaune.enter ⟨msg₁, cpBase⟩ with
                  | done result => exact hDone result
                  | run cr =>
                    have hS1 : (Jaune.Frame.run cr >>= Jaune.settle ⟨msg₁, setStateStack cpBase (loc' ++ b₁)⟩) =
                        (Jaune.Frame.run cr >>= Jaune.settle ⟨msg₁, cpBase⟩) := rfl
                    have hS2 : (Jaune.Frame.run cr >>= Jaune.settle ⟨msg₁, setStateStack cpBase (loc' ++ b₂)⟩) =
                        (Jaune.Frame.run cr >>= Jaune.settle ⟨msg₁, cpBase⟩) := rfl
                    dsimp only
                    rw [hS1, hS2]
                    exact hDone (Jaune.Frame.run cr >>= Jaune.settle ⟨msg₁, cpBase⟩)
          | jump => rw [hCls] at hSpecAll; cases hSpecAll
          | halt => rw [hCls] at hSpecAll; cases hSpecAll
          | push => rw [hCls] at hSpecAll; cases hSpecAll

/-- Terminal `HaltOp` evaluation on a raw state (matching `evalHaltOp` without hidden padding). -/
def evalHaltOpRaw (hop : HaltOp) (ctx : Jaune.CallContext) (s : Jaune.Frame.State) :
    Except Jaune.Fault Jaune.Frame.Exit :=
  match hop with
  | .stop => Jaune.HaltOp.step ctx s .stop
  | .returnOp => Jaune.HaltOp.step ctx s .return_
  | .revertOp => Jaune.HaltOp.step ctx s .revert
  | .invalid => .ok (.halted (.invalidOpcode .none) s)

/-- **Master `HaltOp` Stack-Suffix Theorem.** -/
theorem jaune_haltOp_suffix (hop : HaltOp) (ctx : Jaune.CallContext) (base : Jaune.Frame.State)
    (loc b₁ b₂ : List Jaune.U256) (hCheck : haltOpCheckStack hop loc.length = .ok ()) :
    ExitObsEq
      (evalHaltOpRaw hop ctx (setStateStack base (loc ++ b₁)))
      (evalHaltOpRaw hop ctx (setStateStack base (loc ++ b₂))) := by
  cases hop with
  | stop => exact ⟨rfl, StateObsEq.of_setStateStack base _ _⟩
  | invalid => exact ⟨rfl, StateObsEq.of_setStateStack base _ _⟩
  | returnOp =>
    have h2 : 2 ≤ loc.length := by
      unfold haltOpCheckStack at hCheck
      by_cases h : 2 ≤ loc.length
      · exact h
      · simp [h] at hCheck
    rcases loc with _ | ⟨wOff, _ | ⟨wSz, loc'⟩⟩
    all_goals try (simp at h2)
    unfold evalHaltOpRaw Jaune.HaltOp.step
    simp only [bind, Except.bind, pure, Except.pure, List.cons_append,
      state_popToNat_setStateStack, setStateStack_memoryExpansionCost]
    rw [chargeGas_setStateStack, chargeGas_setStateStack]
    cases base.chargeGas (base.memoryExpansionCost [(wOff.toNat, wSz.toNat)]) with
    | error e =>
      rcases e with ⟨r, t⟩
      exact ⟨rfl, StateObsEq.of_setStateStack t _ _⟩
    | ok s1 =>
      dsimp only [Jaune.Frame.State.readMemory, setStateStack_machine, Jaune.Frame.Exit.catchHalt]
      rw [readMemory_setMachStack, readMemory_setMachStack]
      cases s1.machine.readMemory wOff.toNat wSz.toNat with
      | mk out m' =>
        exact ⟨rfl, StateObsEq.of_setStateStack (s1.withMachine m') _ _⟩
  | revertOp =>
    have h2 : 2 ≤ loc.length := by
      unfold haltOpCheckStack at hCheck
      by_cases h : 2 ≤ loc.length
      · exact h
      · simp [h] at hCheck
    rcases loc with _ | ⟨wOff, _ | ⟨wSz, loc'⟩⟩
    all_goals try (simp at h2)
    unfold evalHaltOpRaw Jaune.HaltOp.step
    simp only [bind, Except.bind, pure, Except.pure, List.cons_append,
      state_popToNat_setStateStack, setStateStack_memoryExpansionCost]
    rw [chargeGas_setStateStack, chargeGas_setStateStack]
    cases base.chargeGas (base.memoryExpansionCost [(wOff.toNat, wSz.toNat)]) with
    | error e =>
      rcases e with ⟨r, t⟩
      exact ⟨rfl, StateObsEq.of_setStateStack t _ _⟩
    | ok s1 =>
      dsimp only [Jaune.Frame.State.readMemory, setStateStack_machine, Jaune.Frame.Exit.catchHalt]
      rw [readMemory_setMachStack, readMemory_setMachStack]
      cases s1.machine.readMemory wOff.toNat wSz.toNat with
      | mk out m' =>
        exact ⟨rfl, StateObsEq.of_setStateStack (s1.withMachine m') _ _⟩

/-! ## 6. Glue-Step Stack-Suffix Lemmas -/

theorem stepGlueJumpdest_suffix (base : Jaune.Frame.State) (loc b₁ b₂ : List Jaune.U256) :
    match stepGlueJumpdest (setStateStack base (loc ++ b₁)),
          stepGlueJumpdest (setStateStack base (loc ++ b₂)) with
    | .error e₁, .error e₂ => ExitObsEq (.ok e₁) (.ok e₂)
    | .ok t₁, .ok t₂ => StateSuffixRel loc b₁ b₂ t₁ t₂
    | _, _ => False := by
  unfold stepGlueJumpdest
  rw [chargeGas_setStateStack, chargeGas_setStateStack]
  cases base.chargeGas Jaune.Gas.jumpdest with
  | error e => rcases e with ⟨r, t⟩; exact ⟨rfl, StateObsEq.of_setStateStack t _ _⟩
  | ok t => exact ⟨t, rfl, rfl⟩

theorem stepGluePush2_suffix (base : Jaune.Frame.State) (w₁ w₂ : Jaune.U256)
    (loc b₁ b₂ : List Jaune.U256) (hEq : b₁.length = b₂.length) :
    match stepGluePush2 (setStateStack base (loc ++ b₁)) w₁,
          stepGluePush2 (setStateStack base (loc ++ b₂)) w₂ with
    | .error e₁, .error e₂ => ExitObsEq (.ok e₁) (.ok e₂)
    | .ok t₁, .ok t₂ =>
        ∃ base', t₁ = setStateStack base' ((w₁ :: loc) ++ b₁) ∧
                 t₂ = setStateStack base' ((w₂ :: loc) ++ b₂)
    | _, _ => False := by
  unfold stepGluePush2
  rw [chargeGas_setStateStack, chargeGas_setStateStack]
  cases base.chargeGas Jaune.Gas.veryLow with
  | error e => rcases e with ⟨r, t⟩; exact ⟨rfl, StateObsEq.of_setStateStack t _ _⟩
  | ok s1 =>
    unfold Jaune.Frame.State.push Jaune.Frame.State.liftMachine Jaune.Machine.push
    simp only [setStateStack_machine, setMachStack_stack, List.length_append, hEq]
    by_cases hRoom : loc.length + b₂.length < 1024
    · simp only [hRoom, ↓reduceIte, List.cons_append]
      exact ⟨s1, rfl, rfl⟩
    · simp only [hRoom, ↓reduceIte]
      exact ⟨rfl, StateObsEq.of_setStateStack s1 _ _⟩

theorem stepGlueIszero_suffix (ctx : Jaune.CallContext) (base : Jaune.Frame.State)
    (w : Jaune.U256) (loc b₁ b₂ : List Jaune.U256) (hEq : b₁.length = b₂.length) :
    match stepGlueIszero ctx (setStateStack base ((w :: loc) ++ b₁)),
          stepGlueIszero ctx (setStateStack base ((w :: loc) ++ b₂)) with
    | .error e₁, .error e₂ => ExitObsEq (.ok e₁) (.ok e₂)
    | .ok t₁, .ok t₂ => StateSuffixRel ((Jaune.U256.eqCheck w 0) :: loc) b₁ b₂ t₁ t₂
    | _, _ => False := by
  unfold stepGlueIszero Jaune.PlainOp.stepCore Jaune.PlainOp.family Jaune.Family.step
    Jaune.WordRow.step Jaune.WordRow.unary Jaune.Frame.State.liftMachine
  simp only [bind, Except.bind, List.cons_append, setStateStack_machine,
    Jaune.Machine.popWords, pop_setMachStack, ↓reduceIte]
  rw [chargeGas_setMachStack, chargeGas_setMachStack]
  cases base.machine.chargeGas Jaune.Gas.veryLow with
  | error e =>
    rcases e with ⟨r, m'⟩
    exact ⟨rfl, StateObsEq.of_setStateStack (base.withMachine m') _ _⟩
  | ok m' =>
    dsimp only
    have hP := push_suffix_rel m' (Jaune.U256.eqCheck w 0) loc b₁ b₂ hEq
    cases hp1 : (setMachStack m' (loc ++ b₁)).push (Jaune.U256.eqCheck w 0) with
    | error e₁ =>
      rcases e₁ with ⟨r₁, m₁⟩
      cases hp2 : (setMachStack m' (loc ++ b₂)).push (Jaune.U256.eqCheck w 0) with
      | ok _ => rw [hp1, hp2] at hP; exact False.elim hP
      | error e₂ =>
        rcases e₂ with ⟨r₂, m₂⟩
        rw [hp1, hp2] at hP; rcases hP with ⟨rfl, rfl, rfl⟩
        exact ⟨rfl, StateObsEq.of_setStateStack (base.withMachine m') _ _⟩
    | ok m₁ =>
      cases hp2 : (setMachStack m' (loc ++ b₂)).push (Jaune.U256.eqCheck w 0) with
      | error _ => rw [hp1, hp2] at hP; exact False.elim hP
      | ok m₂ =>
        rw [hp1, hp2] at hP; rcases hP with ⟨rfl, rfl⟩
        exact ⟨base.withMachine m', rfl, rfl⟩

theorem stepGlueJump_suffix (base : Jaune.Frame.State) (d₁ d₂ : Jaune.U256)
    (loc b₁ b₂ : List Jaune.U256) :
    match stepGlueJump (setStateStack base ((d₁ :: loc) ++ b₁)),
          stepGlueJump (setStateStack base ((d₂ :: loc) ++ b₂)) with
    | .error e₁, .error e₂ => ExitObsEq (.ok e₁) (.ok e₂)
    | .ok t₁, .ok t₂ => StateSuffixRel loc b₁ b₂ t₁ t₂
    | _, _ => False := by
  unfold stepGlueJump Jaune.Frame.State.pop Jaune.Frame.State.liftMachineValue
  simp only [List.cons_append, setStateStack_machine, pop_setMachStack, withMachine_setStateStack_mach]
  rw [chargeGas_setStateStack, chargeGas_setStateStack]
  cases base.chargeGas Jaune.Gas.mid with
  | error e => rcases e with ⟨r, t⟩; exact ⟨rfl, StateObsEq.of_setStateStack t _ _⟩
  | ok t => exact ⟨t, rfl, rfl⟩

theorem stepGlueJumpi_suffix (base : Jaune.Frame.State) (d₁ d₂ cond : Jaune.U256)
    (loc b₁ b₂ : List Jaune.U256) :
    match stepGlueJumpi (setStateStack base ((d₁ :: cond :: loc) ++ b₁)),
          stepGlueJumpi (setStateStack base ((d₂ :: cond :: loc) ++ b₂)) with
    | .error e₁, .error e₂ => ExitObsEq (.ok e₁) (.ok e₂)
    | .ok (c₁, t₁), .ok (c₂, t₂) => c₁ = cond ∧ c₂ = cond ∧ StateSuffixRel loc b₁ b₂ t₁ t₂
    | _, _ => False := by
  unfold stepGlueJumpi Jaune.Frame.State.pop Jaune.Frame.State.liftMachineValue
  simp only [List.cons_append, setStateStack_machine, pop_setMachStack, withMachine_setStateStack_mach]
  rw [chargeGas_setStateStack, chargeGas_setStateStack]
  cases base.chargeGas Jaune.Gas.high with
  | error e => rcases e with ⟨r, t⟩; exact ⟨rfl, StateObsEq.of_setStateStack t _ _⟩
  | ok t => exact ⟨rfl, rfl, t, rfl, rfl⟩

end Dreggference.Evm
