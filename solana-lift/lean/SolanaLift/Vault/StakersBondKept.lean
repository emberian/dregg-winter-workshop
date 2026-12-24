-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.StakersBond1
import SolanaLift.Vault.StakersBond2
import SolanaLift.Vault.StakersBond3
import SolanaLift.Vault.StakersBond4
import SolanaLift.Vault.StakersBond5

/-! # `bond` leaves the vault's books as they are -/

namespace SolanaLift.Vault.Stakers
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit PanZk.Zkvm.SolanaSquared.Book Crossing Life

set_option autoImplicit false

variable {S : Runtime} {Tx : Acc → Prop} {K : List UInt8 → Nat → UInt64} {Q : Asked} {H : Comp} {N : Native Unit} {vault : Dg}

theorem bond_shapes : ∀ w ∈ bondShapes, w = bondShapes.getD 0 [] ∨ w = bondShapes.getD 1 [] ∨ w = bondShapes.getD 2 [] ∨ w = bondShapes.getD 3 [] ∨ w = bondShapes.getD 4 [] := by decide +kernel
theorem bond_kept (T : Tidy' S) (Y : SystemDoes S) : Kept H N vault S Tx K Q 1 bond :=
  aside_kept (Ks := bondKs) (by decide) (by decide) (fun B r i hi => Nat.lt_of_lt_of_le ((by decide : ∀ i ∈ bondKs, i < 14) i hi) (at_least (N := 14) B (by decide) rfl r))
    (endsAs_stages T Y (h := bond) (ps := bondApart) (by decide) (by decide +kernel) ⟨_, _, _, rfl⟩ (J := bondJ) (n := 12000) [bondPast, bondThrough]
      (fun x => (Runs.either (i := 80) (by decide +kernel) (Runs.flat x)).elim (⟨bondPast, List.mem_cons_self, ·⟩) (⟨bondThrough, List.mem_cons_of_mem _ List.mem_cons_self, ·⟩))
      fun y hy w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl <;> rcases bond_shapes w hw with rfl | rfl | rfl | rfl | rfl
        · exact Bond1.bond_past_1
        · exact Bond2.bond_past_2
        · exact Bond3.bond_past_3
        · exact Bond4.bond_past_4
        · exact Bond5.bond_past_5
        · exact Bond1.bond_1
        · exact Bond2.bond_2
        · exact Bond3.bond_3
        · exact Bond4.bond_4
        · exact Bond5.bond_5)

#assert_std_axioms bond_kept
end SolanaLift.Vault.Stakers
