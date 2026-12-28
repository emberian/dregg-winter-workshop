-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SolanaSquaredSbpfGeneralReading
import SolanaLift.SolanaSquaredSbpfGeneralPermissions

/-! # Rent for marked accounts and owners selected under the initial root

The check is against the raw, pre-closure size. A closure can discharge
the test only when the same row's owner and balance give the bank-side
closure predicate.
-/

namespace SolanaLift.SolanaSquared.SbpfGeneral

open Svm PanZk.Zkvm PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.SbpfEvidence
open SolanaLift.SolanaSquared.SbpfEvidence (pubkeyOfDg_zero dgOfPubkey_pubkeyOfDg)

set_option autoImplicit false

variable {v : AccountView} {x : Patch} {t : TxnCtx} {instr : InstrInfo} {i : Nat}
  {curve : RegionPost}

theorem Matches.closure (m : Matches x t instr i v) (ordinary : v.program = false) :
    gone x.old x.account = v.gone := by
  have z : decide (x.lamports = 0) = decide (v.lam' = 0#64) := by
    rw [m.lam']
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact ⟨fun h => BitVec.eq_of_toNat_eq h, fun h => by rw [h]; rfl⟩
  simp only [gone, Patch.account, Patch.copied, Patch.paid, m.owner, m.owner',
    dgOfPubkey_pubkeyOfDg, z, AccountView.gone, AccountView.stays, AccountView.isToken,
    AccountView.is2022, AccountView.same, ordinary, Bool.not_false, Bool.and_true]

theorem Matches.rent_for (m : Matches x t instr i v) (a : AccountAccess curve v)
    (ordinary : v.program = false) (due : (v.came || (v.own && v.here)) = true) :
    (x.account.owner = Pubkey.zero ∧ x.account.data.size = 0) ∨ gone x.old x.account = true ∨
      2575 * (x.account.data.size + 128) ≤ x.account.lamports ∨
      (x.old.data.size = x.account.data.size ∧ x.old.lamports ≤ x.account.lamports) := by
  rw [m.closure ordinary]
  simp only [Patch.account, Patch.copied, Patch.paid, m.owner', m.len', m.lam', m.len, m.lam]
  rcases a.rentFor due with empty | enough | ⟨len, le⟩
  · rcases Bool.or_eq_true_iff.mp empty with empty | closed
    · simp only [AccountView.empty', Bool.and_eq_true, decide_eq_true_eq] at empty
      exact Or.inl ⟨by rw [empty.1, pubkeyOfDg_zero], by rw [empty.2]; rfl⟩
    · exact Or.inr (Or.inl closed)
  · rw [a.lamports.2, Nat.mul_comm _ 2575] at enough
    exact Or.inr (Or.inr (Or.inl enough))
  · exact Or.inr (Or.inr (Or.inr ⟨congrArg BitVec.toNat len, le⟩))

#assert_std_axioms Matches.closure Matches.rent_for

end SolanaLift.SolanaSquared.SbpfGeneral
