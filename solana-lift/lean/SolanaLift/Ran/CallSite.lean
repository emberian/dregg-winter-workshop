-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Ran.Log
import Dsig.Tooth

/-!
# The instruction dispatched by a successful invoke syscall

For either ABI the five register arguments determine a single instruction,
transaction context and compute budget. The SVM has pushed that instruction
and completed its dispatch before returning success to the caller.
-/

namespace SolanaLift.Ran
open Svm

set_option autoImplicit false

/-- Recover the child of a successful invoke handler directly from the
registers and memory at the syscall, including the stack push and dispatch. -/
theorem dispatched_at {env : ExecEnv} {m : MemCfg} {key : U32} {abi : Sys.CpiAbi}
    {n : Nat} {s s' : VmState} {e e' : InvokeCtx}
    (form : formOf env.features key = some abi)
    (back : syscallHandler env.features m (executeInstrN n env) key s e = ⟨.ok (), s', e'⟩) :
    ∃ i U u depth V, CallsAt m abi s e i U u ∧ n = depth + 1 ∧ U.push i = .ok V ∧
      (executeInstrN n env U i u).result = .ok () ∧
      (dispatch (executeInstrN depth env) env V i u).result = .ok () ∧
      (executeInstrN n env U i u).txn = (dispatch (executeInstrN depth env) env V i u).txn.pop.1 := by
  obtain ⟨_, ran⟩ := form_runs form _ _ _ back
  obtain ⟨i, U, u, asked, ok, -⟩ := halves ran
  cases n with
  | zero =>
    rw [executeInstrN] at ok
    split at ok <;> cases ok
  | succ depth =>
    cases pushed : U.push i with
    | error err => rw [executeInstrN, pushed] at ok; cases ok
    | ok V =>
      have exec := executeInstrN_succ depth env U V i u pushed
      exact ⟨i, U, u, depth, V, asked, rfl, pushed, ok, exec.2 ok, exec.1⟩

/-- Replacing the program, input table or compute budget at the same
invocation site cannot produce a different valid call. -/
#tooth tooth_call_substitution : ∀ {m : MemCfg} {abi : Sys.CpiAbi} {s : VmState} {e : InvokeCtx}
    {i j : InstrInfo} {U V : TxnCtx} {u v : Nat},
    CallsAt m abi s e i U u → (i ≠ j ∨ U ≠ V ∨ u ≠ v) → ¬ CallsAt m abi s e j V v := by
  intro m abi s e i j U V u v first changed second
  obtain ⟨sameI, sameU, sameUts⟩ := calls_one first second
  rcases changed with h | h | h
  · exact h sameI
  · exact h sameU
  · exact h sameUts

#assert_std_axioms dispatched_at tooth_call_substitution

end SolanaLift.Ran
