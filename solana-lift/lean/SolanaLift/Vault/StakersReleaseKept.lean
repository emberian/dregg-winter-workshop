-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.StakersAside

/-! # `release` leaves the vault's books as they are -/

namespace SolanaLift.Vault.Stakers
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit PanZk.Zkvm.SolanaSquared.Book Crossing Life

set_option autoImplicit false

variable {S : Runtime} {Tx : Acc → Prop} {K : List UInt8 → Nat → UInt64} {Q : Asked} {H : Comp} {N : Native Unit} {vault : Dg}

theorem release_kept (T : Tidy' S) (Y : SystemDoes S) : Kept H N vault S Tx K Q 1 release :=
  aside_kept (Ks := releaseKs) (by decide) (by decide) (fun B r i hi => Nat.lt_of_lt_of_le ((by decide : ∀ i ∈ releaseKs, i < 7) i hi) (at_least (N := 7) B (by decide) rfl r))
    (endsAs_but T Y (ps := releaseApart) (by decide) (by decide +kernel) ⟨_, _, _, rfl⟩ (J := releaseJ) (n := 8000) (by decide +kernel))

#assert_std_axioms release_kept
end SolanaLift.Vault.Stakers
