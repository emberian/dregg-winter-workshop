-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Whole.Solana
import SolanaLift.Whole.Witness

/-!
# The day of deployment meets what is taken for granted

`a_first_day`: a chain on which the program was just deployed, and nothing has run yet, meets every premise of `solana_squared_holds`, with a runtime from then on that has the specification's hash and the specification's addresses. So no
two of the premises contradict each other. It has no vault yet, and the statement says nothing of it; a vault that opened, took an entry and ended is in the world of `Whole/Witness`, whose runs are the model's (`a_world`).
-/

namespace SolanaLift.SolanaSquared.Whole
open Trjitt Trjitt.Sbpf PanZk.Zkvm SolanaLift.SolanaSquared SolanaLift.Vault SolanaLift.Asm Kit
open SolanaLift.Ran (accOf accOf_shows accOf_sound worldOf dgK keyOfDg anyDay chainOf ShowsA)
open PanZk.Zkvm.SolanaSquared.Book (Dg Asked)
open PanZk.Zkvm.Samasika.Finality (toyTable toyOff)
open Dsig.Piop

set_option autoImplicit false

/-- An account in a memory of its own is there, whole. -/
theorem accOf_full {a : Svm.Account} (h1 : a.lamports < 2 ^ 64) (h2 : a.data.size ≤ Svm.maxPermittedDataLength) : Full (accOf a) := by
  have m : Svm.maxPermittedDataLength = 10485760 := rfl
  have sh := accOf_shows h1 h2
  have so := accOf_sound a
  have e : accOf a = ⟨memWith (Ran.headed a), input⟩ := by unfold accOf; rw [ite_eq_left h2]
  have ln := sh.len_eq
  refine ⟨so.flat, ⟨so.low, so.high⟩, by rw [ln]; have : maxLen = 16777216 := rfl; omega, ?_⟩
  rw [ln, e]
  have short : (Ran.headed a).length < 2 ^ 31 := by rw [Ran.headed_length]; omega
  intro i hi
  have := (mem_byte short (i := 40 + i) (by rw [Ran.headed_length]; omega)).2
  rwa [ofNat_add, show input + aOwner + i = input + (40 + i) by have : aOwner = 40 := rfl; omega]

/-- The clock of the slot `t`. -/
def clockOf (t : Nat) : Svm.ClockSysvar := ⟨t, 0, 0, 0, 0⟩
/-- The chain of the slot `t`, with the specification's hash and addresses, and 3,480 lamports a byte for a year, of which two make an account exempt. -/
def solanaAt (t : Nat) : Chain := chainOf (clockOf t) ⟨3480, 0x4000000000000000, 50⟩ (by decide +kernel) (by decide +kernel)

/-- An address is found by the chain when the specification finds it. -/
theorem derived_same (t : Nat) (I : Dg) (seeds : List (List UInt8)) (x : Dg) : Derived ((solanaAt t).run I) I seeds x ↔ Derived anyDay I seeds x := by
  have one : ∀ (p : UInt64) (l : List (UInt64 × UInt64)) (q : UInt64) (g g' : GuestMem), Tell g p l →
      ((solanaAt t).run I sysFindPda [p, .ofNat l.length, q, .ofNat pdaAt, .ofNat bumpAt] g = some (0, g') ↔ anyDay sysFindPda [p, .ofNat l.length, q, .ofNat pdaAt, .ofNat bumpAt] g = some (0, g')) := fun p l q g g' tl => by
    have sr : ∀ (I : Dg) (s : List (List UInt8)), (solanaAt t).find I s = Ran.search I s := Ran.search_is (solanaAt t) rfl
    constructor
    · intro h
      obtain ⟨-, F, h⟩ := run_some h
      rw [does_find] at h
      show Ran.runtimeOf _ _ _ sysFindPda _ g = _
      rw [Ran.runtime_goes (by decide) F, Ran.plain_find]
      unfold Ran.doFind
      obtain ⟨l', e, h⟩ := Option.bind_eq_some_iff.1 h
      rw [e]
      simp only [Option.bind_some]
      split at h
      · rename_i r
        obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.1 h
        rw [ite_eq_left r, ← sr, hy]
        dsimp only
        rw [h]; rfl
      · cases h
    · intro h
      obtain ⟨F, h⟩ := Ran.runtime_some (by decide) h
      rw [Ran.plain_find] at h
      unfold Ran.doFind at h
      refine run_goes F ?_
      rw [does_find]
      obtain ⟨l', e, h⟩ := Option.bind_eq_some_iff.1 h
      rw [e]
      simp only [Option.bind_some]
      split at h
      · rename_i r
        rw [ite_eq_left r, sr]
        split at h
        · rename_i y hy
          rw [hy]
          obtain ⟨m, h, e'⟩ := Option.map_eq_some_iff.1 h
          cases e'
          exact h
        · cases h
      · cases h
  unfold Derived
  constructor
  · rintro ⟨g, g', p, l, h1, h2, h3, h4, h5⟩
    exact ⟨g, g', p, l, h1, h2, h3, (one _ l p g g' h2).1 h4, h5⟩
  · rintro ⟨g, g', p, l, h1, h2, h3, h4, h5⟩
    exact ⟨g, g', p, l, h1, h2, h3, (one _ l p g g' h2).2 h4, h5⟩

section
variable {E M : Type} [LawfulIntegralDomain E] [DecidableEq E]

/-- The deployment of the file `out`, on its first day. -/
noncomputable def firstDeployment (out : Assembled) (room : Room E) (reading : Reading) : Deployment E Nat M where
  base := { there out Ran.keccak (fun _ _ => 0) room reading [] (worldOf fun _ => Svm.emptyAccount) with
    vaults := fun _ => False
    now := 0
    later := fun t => (solanaAt t).run progK
    machine := fun t => handlerOf ((solanaAt t).run progK) fun _ _ => 0
    rate := (solanaAt 0).rate
    years := (solanaAt 0).years }
  address := keyOfDg progK
  history := []
  bank := fun _ => Svm.emptyAccount

/-- **The first day of a deployment** meets all that is taken for granted. -/
theorem a_first_day {out : Assembled} (b : build = .ok out) (room : Room E) (reading : Reading) : Assumes (firstDeployment (M := M) out room reading) := by
  have small : Unit → (Svm.emptyAccount : Svm.Account).lamports < 2 ^ 64 ∧ (Svm.emptyAccount : Svm.Account).data.size ≤ Svm.maxPermittedDataLength := fun (_ : Unit) => by decide
  have pk : dgK (keyOfDg progK) = progK := Ran.dgK_keyOf _
  refine
    { emitted := b
      program_ := by show dgK (keyOfDg progK) ≠ _; rw [pk]; decide
      one := fun _ h => h.elim
      system := fun _ h => h.elim
      few := by show 0 < 2 ^ 36; decide
      soon := by show 0 < 2 ^ 62; decide
      accounts := fun k => ⟨accOf_full (small ()).1 (small ()).2, fun z hz => ?_⟩
      up := fun t _ lt => ?_
      genesis := fun r hr => absurd hr List.not_mem_nil
      shown := fun r hr => absurd hr List.not_mem_nil
      certified := fun r hr => absurd hr List.not_mem_nil
      carried := fun _ _ _ _ c => by cases c
      third := fun _ => by show toyTable.Third toyOff; decide
      votes := fun _ => ⟨fun _ _ _ _ _ h _ => absurd h Bool.false_ne_true, fun _ _ _ _ h => absurd h Bool.false_ne_true, fun _ _ _ _ _ _ _ h _ _ => absurd h Bool.false_ne_true⟩
      signs := fun _ _ _ h => h.elim
      happened := .deployed 0 (fun k => small ()) (fun k => by show Svm.Pubkey.systemProgram ≠ keyOfDg progK; exact fun e => absurd ((congrArg dgK e).symm.trans Ran.dgK_zero) (by rw [pk]; decide)) fun _ h => h.elim
      instructions := fun _ h => h.elim }
  · obtain ⟨y, h1, h2⟩ := (accOf_shows (small ()).1 (small ()).2).lamports
    cases (h1.symm.trans hz)
    rw [h2]; decide
  · have ts : (solanaAt t).slot.toNat = t := by show (UInt64.ofNat t).toNat = t; rw [UInt64.toNat_ofNat']; omega
    show Setup.Up _ t
    have p : (firstDeployment (E := E) (M := M) out room reading).setup.program = progK := pk
    refine ⟨?_, run_serves, by rw [p]; exact run_pays, run_rents⟩
    rw [p]
    exact ⟨run_tidy, run_system, run_hashes, answers_handlerOf _ _, fun s h => (run_tells h).trans ts, run_priced, fun seeds x => derived_same t progK seeds x⟩
end

end SolanaLift.SolanaSquared.Whole

#assert_std_axioms SolanaLift.SolanaSquared.Whole.a_first_day
