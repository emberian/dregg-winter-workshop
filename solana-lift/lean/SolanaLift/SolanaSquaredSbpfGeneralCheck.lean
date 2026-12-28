-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SolanaSquaredSbpfGeneralWitness
import SolanaLift.SolanaSquaredSbpfGeneralReading
import SolanaLift.SolanaSquaredSbpfGeneralRent

/-! # Concrete witnesses of the runtime-side premises -/

namespace SolanaLift.SolanaSquared.SbpfGeneral.Examples

open Svm PanZk.Zkvm SolanaLift.SbpfZkExec
open PanZk.Zkvm.SolanaSquared.SbpfEvidence (typedRent getRent rentBytes)
open PanZk.Zkvm.SbpfWordSem (inputBase stackBase)
open SolanaLift.SolanaSquared.SbpfEvidence.Witness

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

def bank : ExecEnv :=
  { env0 with sysvars := ({} : SysvarCache).restoreOne Pubkey.sysvarRent 1000000 (ofByteList rentBytes) }

theorem bank_ok : Rent.Bank bank :=
  ⟨SysvarCache.restoreOne_coherent SysvarCache.coherent_empty Pubkey.sysvarRent 1000000
    (ofByteList rentBytes), by decide +kernel, rfl⟩

theorem typed_ok : Rent.Allowed bank (typedRent 1 stackBase 0 0 0 0) :=
  ⟨.typed _ _ _ _ _ _ (by decide), fun _ => by decide, fun h => absurd h (by decide)⟩

theorem slice_ok : Rent.Allowed bank (getRent 1 inputBase stackBase 0) :=
  ⟨.get _ _ _ _, fun h => absurd h (by decide), fun _ _ => by decide⟩

theorem typed_rejected : ¬ Rent.Allowed bank (typedRent 1 inputBase 0 0 0 0) :=
  fun h => absurd (h.typed rfl) (by decide)

theorem slice_rejected : ¬ Rent.Allowed bank (getRent 1 stackBase inputBase 0) :=
  fun h => absurd (h.slice rfl rfl) (by decide)

/-- No instruction account is required to charge the transaction payer.
No position of this table besides the payer changes. -/
def ping_reading : ReadsRun v0 ping { t0 with stack := [⟨ask, 0⟩] } txn ask
    (fun _ => payer0) (fun _ => none) [0] where
  entry := ping_entry
  charged := {
    pays := ⟨payerAcc0 5000000, rfl, by decide, rfl⟩
    rest := by
      intro i ne
      match i with
      | 0 => exact absurd rfl ne
      | 1 | 2 => rfl
      | j + 3 =>
        rw [Array.getElem?_eq_none (by change 3 ≤ j + 3; omega),
            Array.getElem?_eq_none (by change 3 ≤ j + 3; omega)] }
  keys := rfl
  payer := by simp
  distinct := by simp
  covers := by simp [Covers, ask]
  addresses := by intro i hi; cases List.mem_singleton.mp hi; rfl
  present := by intro i hi; cases List.mem_singleton.mp hi; exact Nat.zero_lt_succ _
  walk := {
    cursor := fun _ => (8, #[])
    table := fun _ => txn
    start := rfl
    initial := rfl
    records := fun _ h => absurd h (Nat.not_lt_zero _) }
  ordinary := by intro i hi; cases List.mem_singleton.mp hi; exact ⟨rfl, rfl⟩
  rent := fun _ _ h => nomatch h

theorem ping_success :
    bpfExecute (executeInstrN 1 env0) env0 txn ask 200000
        ⟨v0.rc.loaded, v0.rc.loaded.toProgram env0.features⟩ false =
      { txn := txn, cu := 199996, result := .ok () } := by
  obtain ⟨_, ser, exe⟩ := ping_executes
  exact exe.trans (ping_reading.outcome_eq ser)

#assert_std_axioms bank_ok typed_ok slice_ok typed_rejected slice_rejected ping_reading ping_success

end SolanaLift.SolanaSquared.SbpfGeneral.Examples
