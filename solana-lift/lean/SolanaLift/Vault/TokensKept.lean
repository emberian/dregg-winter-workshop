-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.RecordsKept
import SolanaLift.Vault.Tokens

/-!
# A token account comes home, and the vault's books are right

`fetch_kept`: a run of `fetch` leaves the port as it is. The token account and the reserve are the token program's, before and after, so they are no record of any vault. What the tokens do is
`PanZk.Zkvm.TokenHomes`; the port is of lamports. That a run of `send` is one entry of the model's queue is not here yet, and `send` is not in the program's table.
-/

namespace SolanaLift.Vault
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit PanZk.Zkvm.SolanaSquared.Book Crossing Life Tokens

set_option autoImplicit false

section
variable {S : Runtime} {Tx : Acc → Prop} {K : List UInt8 → Nat → UInt64} {Q : Asked} {H : Comp} {N : Native Unit} {vault : Dg}

def fetchKs : List Nat := [0, 1, 2, 3, 4]
def fetchJ : List Join := []
theorem fetch_runs : sweepsBut fetchApart fetchKs (fun _ => fetchJ) Tokens.fetch 6000 (fun who o => tidy (who 3 + 1) fetchKs who (fun _ _ => false) o && sits (who 3 + 1) o && untouches o.at_ (who 3 + 1)) = true := by
  decide +kernel
theorem fetch_kept (T : Tidy' S) (Y : SystemDoes S) : Kept H N vault S Tx K Q 3 Tokens.fetch :=
  still_ends (Ks := fetchKs) (by decide) (by decide) (fun B r => by rw [count_is (N := 6) (by decide +kernel) B r]; decide) (endsAs_but T Y (by decide) (by decide) ⟨_, _, _, rfl⟩ fetch_runs)
end

#assert_std_axioms fetch_kept
end SolanaLift.Vault
