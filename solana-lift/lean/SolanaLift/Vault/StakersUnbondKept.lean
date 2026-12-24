-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.StakersAside

/-! # `unbond` leaves the vault's books as they are -/

namespace SolanaLift.Vault.Stakers
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit PanZk.Zkvm.SolanaSquared.Book Crossing Life

set_option autoImplicit false

variable {S : Runtime} {Tx : Acc → Prop} {K : List UInt8 → Nat → UInt64} {Q : Asked} {H : Comp} {N : Native Unit} {vault : Dg}

set_option maxRecDepth 100000 in
theorem unbond_1 : unbondOk (unbondShapes.getD 0 []) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem unbond_2 : unbondOk (unbondShapes.getD 1 []) = true := by decide +kernel
theorem unbond_shapes : ∀ w ∈ unbondShapes, w = unbondShapes.getD 0 [] ∨ w = unbondShapes.getD 1 [] := by decide +kernel
theorem unbond_kept (T : Tidy' S) (Y : SystemDoes S) : Kept H N vault S Tx K Q 1 unbond :=
  aside_kept (Ks := unbondKs) (by decide) (by decide) (fun B r i hi => Nat.lt_of_lt_of_le ((by decide : ∀ i ∈ unbondKs, i < 8) i hi) (at_least (N := 8) B (by decide) rfl r))
    (endsAs_stages T Y (h := unbond) (ps := unbondApart) (by decide) (by decide +kernel) ⟨_, _, _, rfl⟩ (J := unbondJ) (n := 12000) [unbondWay]
      (fun x => ⟨unbondWay, List.mem_cons_self, x⟩)
      fun y hy w hw => by
        cases List.mem_singleton.1 hy
        rcases unbond_shapes w hw with rfl | rfl
        · exact unbond_1
        · exact unbond_2)

#assert_std_axioms unbond_kept
end SolanaLift.Vault.Stakers
