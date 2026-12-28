-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredAgileReplaceTrace
import Dsig.Tooth

/-! # Controls for the migration boundary -/

namespace PanZk.Zkvm.SolanaSquared.Agile.ReplaceChecks

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.ZkLean.AgileVerifier

set_option autoImplicit false

/-- Exercise the two region-15 activations of stay with explicit term
replies. A different high limb leaves equality successful with flag
zero. The enclosing assertion must trap on that exact return. -/
private def compareRoots (high flag : Word) (ok : Bool) : Bool :=
  let eq : List (Query × Reply) := [
    (.read 600#64, [200#64, 0#64]), (.read 601#64, [300#64, 0#64]),
    (.read 500#64, [10#64, 0#64]), (.read 501#64, [510#64, 520#64]),
    (.alloc [(200#64, 0#64), (300#64, 0#64)], [700#64]),
    (.call 14#64 510#64 700#64 2#64 [], [704#64, 1#64, 0#64]), (.read 704#64, [708#64, 300#64]),
    (.alloc [(200#64, 0#64), (300#64, 0#64)], [710#64]),
    (.call 14#64 520#64 710#64 1#64 [], [714#64, 0#64, 0#64]), (.read 714#64, [718#64, 300#64]),
    (.read 708#64, [4#64, 5#64]), (.read 709#64, [6#64, 7#64]),
    (.read 718#64, [4#64, 5#64]), (.read 719#64, [6#64, high]),
    (.alloc [(flag, 300#64)], [604#64])]
  let parent : List (Query × Reply) := [
    (.read 100#64, [200#64, 0#64]), (.read 101#64, [300#64, 0#64]),
    (.read 400#64, [14#64, 0#64]), (.read 401#64, [500#64, 0#64]),
    (.alloc [(200#64, 0#64), (300#64, 0#64)], [600#64]),
    (.call 15#64 500#64 600#64 3#64 [], [604#64, 0#64, 0#64]), (.read 604#64, [flag, 300#64])]
  let log := if ok then parent ++ [(.alloc [(0#64, 300#64)], [612#64])] else parent
  decide (evalSrc evalCodeSrc 500#64 600#64 3#64 [] (eq.map Prod.snd) = ⟨604#64, 0#64, 0#64, eq⟩) &&
  decide (evalSrc evalCodeSrc 400#64 100#64 4#64 [] (log.map Prod.snd) =
    ⟨if ok then 612#64 else 0#64, 0#64, if ok then 0#64 else 2#64, log⟩)

#guard compareRoots 7#64 1#64 true
#guard compareRoots 8#64 0#64 false
#guard !compareRoots 8#64 1#64 true

private def contextCode : Code :=
  .assert (.eq (.rd (.lit (.b1 .nil)) (.lit (.b0 (.b1 .nil)))) (.lit (.b1 .nil)))

/-- The same verifier can accept the actual header and reject the pair
even with the correct key, both flows zero and all messages empty. -/
#tooth context_changes_verdict :
    ∀ (I : Interp) (x y : Nat),
      (contextCode.go I (tapesC zeros (head x y 1) zeros zeros zeros noMsgs) zerosC).1 = true ∧
      (contextCode.go I (tapesC zeros (pair x y) zeros zeros zeros noMsgs) zerosC).1 = false :=
  fun _ _ _ => ⟨rfl, rfl⟩

#tooth context_not_local : ¬ ReadsMigration contextCode := by
  intro reads
  let I : Interp := ⟨fun _ _ => 0, fun _ _ _ => 0, fun _ _ _ _ => 0, fun _ _ => 0⟩
  have same := reads I (tapesC zeros (head 1 1 1) zeros zeros zeros noMsgs)
    (tapesC zeros (pair 1 1) zeros zeros zeros noMsgs) rfl rfl rfl
  have bad := context_changes_verdict I 1 1
  rw [bad.1, bad.2] at same
  contradiction

#tooth changed_root_refused :
    ∀ {m : Heap} {tb : Word} {x y ctx : Dg} {I : Interp},
      x ≠ y → ¬ MigrationEval I m tb stay x y ctx :=
  fun ne h => ne h.stay_root

#tooth extra_challenge_refused :
    ∀ {m : Heap} {sp : SpongeRel} {p tb hint : Word} {x y ctx : Dg},
      (m (tb + 4#64)).2 ≠ 0#64 → ¬ MigrationCall m sp p tb hint x y ctx :=
  fun ne h => ne h.empty

/-- A nonzero flow and nonzero context are observable in the tape
model. Neither one affects the wallet comparison. This is a witness
for the evaluator contract, with no claim of a complete ledger run. -/
#tooth stay_with_extra_inputs : ∀ I : Interp,
    ∃ m : Heap, MigrationEval I m 100#64 stay ⟨9,0,0,0⟩ ⟨9,0,0,0⟩ ⟨1,0,0,0⟩ ∧
      evalTape m 100#64 2 0 = 9 ∧ evalTape m 100#64 1 2 = 1 ∧
      PanZk.ZkLean.AgileVerifier.Took I stay.code stay.vk stay.rounds (pair 9 9) zeros zeros
        (migrationMessages m 100#64) zeros := by
  intro I
  let m : Heap := fun p =>
    if p = 101#64 then (200#64, 3#64)
    else if p = 102#64 then (200#64, 1#64)
    else if p = 200#64 ∨ p = 202#64 then (9#64, 0#64)
    else if p = 204#64 then (1#64, 0#64)
    else (0#64, 0#64)
  have yes : MigrationEval I m 100#64 stay ⟨9,0,0,0⟩ ⟨9,0,0,0⟩ ⟨1,0,0,0⟩ := by
    refine ⟨rfl, ?_, ?_, ?_⟩
    · funext i
      match i with
      | 0 | 1 | 2 => unfold m; decide +kernel
      | j + 3 =>
        rw [evalTape, ite_eq_left (by decide)]
        change (if j + 3 < 3 then _ else _) = _
        rw [ite_eq_right (by omega)]
        rfl
    · funext i
      rw [evalTape, ite_eq_left (by decide)]
      change (if i < 0 then _ else _) = _
      rw [ite_eq_right (Nat.not_lt_zero i)]
      rfl
    · change (evalTape m 100#64 1 0 == evalTape m 100#64 1 1) = true
      unfold m
      decide +kernel
  refine ⟨m, yes, ?_, ?_, yes.took stay_reads⟩ <;> unfold m <;> decide +kernel

#assert_std_axioms stay_with_extra_inputs context_changes_verdict context_not_local changed_root_refused extra_challenge_refused

end PanZk.Zkvm.SolanaSquared.Agile.ReplaceChecks
