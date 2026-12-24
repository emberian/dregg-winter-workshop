-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.StakersAside

/-! # `certify` leaves the vault's books as they are -/

namespace SolanaLift.Vault.Stakers
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit PanZk.Zkvm.SolanaSquared.Book Crossing Life

set_option autoImplicit false

variable {S : Runtime} {Tx : Acc → Prop} {K : List UInt8 → Nat → UInt64} {Q : Asked} {H : Comp} {N : Native Unit} {vault : Dg}

theorem certify_kept (T : Tidy' S) (Y : SystemDoes S) : Kept H N vault S Tx K Q 0 certify :=
  aside_kept (Ks := [0]) (by decide) (by decide) (fun B r i hi => by cases List.mem_singleton.1 hi; exact at_least (N := 1) B (by decide) rfl r)
    (endsAs_of T Y (by decide) (J := fun _ => certifyJ) (n := 4000) (by decide +kernel))

#assert_std_axioms certify_kept
end SolanaLift.Vault.Stakers
