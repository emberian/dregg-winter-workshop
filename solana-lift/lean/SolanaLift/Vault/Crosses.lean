-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Table

/-!
# An account that goes down is an entry

`TAKE` copies an account into a shell, and gives an empty address to the bridge at once; `SEAL` puts what its program gave up into the vault's queue. Each run of either leaves the vault with one entry more,
of the account's lamports, or, where a program has still to give the account up, as it was. The accounts that they write are run through in every way in which they can be the same.
-/

namespace SolanaLift.Vault
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit PanZk.Zkvm.SolanaSquared.Book Life Crossing

set_option autoImplicit false

theorem crossing_seal_runs : sweepsOf [0, 1, 2, 3, 4] (fun _ => sealedJ) Crossing.seal_ 4000 (fun who o => isSent (who 3 + 1) o || untouches o.at_ (who 3 + 1)) = true := by decide +kernel
def takeSays (who : Nat → Nat) (o : Trail) : Bool := isSent (who 4 + 1) o || untouches o.at_ (who 4 + 1)
theorem take_runs_1 : sweepsIn ((shapes 5).take 1) [0, 2, 3, 4, 5] (fun _ => sealedJ) Crossing.take 4000 takeSays = true := by decide +kernel
theorem take_runs_2 : sweepsIn (((shapes 5).drop 1).take 4) [0, 2, 3, 4, 5] (fun _ => sealedJ) Crossing.take 4000 takeSays = true := by decide +kernel
theorem take_runs_3 : sweepsIn (((shapes 5).drop 1).drop 4) [0, 2, 3, 4, 5] (fun _ => sealedJ) Crossing.take 4000 takeSays = true := by decide +kernel
theorem crossing_take_runs : sweepsOf [0, 2, 3, 4, 5] (fun _ => sealedJ) Crossing.take 4000 (fun who o => isSent (who 4 + 1) o || untouches o.at_ (who 4 + 1)) = true :=
  sweepsIn_cut 1 take_runs_1 (sweepsIn_cut 4 take_runs_2 take_runs_3)

#assert_std_axioms crossing_seal_runs crossing_take_runs
end SolanaLift.Vault
