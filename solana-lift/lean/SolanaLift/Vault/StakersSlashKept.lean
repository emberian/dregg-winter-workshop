-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.StakersAside

/-! # `slash` leaves the vault's books as they are -/

namespace SolanaLift.Vault.Stakers
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit PanZk.Zkvm.SolanaSquared.Book Crossing Life

set_option autoImplicit false

variable {S : Runtime} {Tx : Acc → Prop} {K : List UInt8 → Nat → UInt64} {Q : Asked} {H : Comp} {N : Native Unit} {vault : Dg}

set_option maxRecDepth 100000 in
theorem slash_past_1 : slashOk slashPast (slashShapes.getD 0 []) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem slash_past_2 : slashOk slashPast (slashShapes.getD 1 []) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem slash_1 : slashOk slashThrough (slashShapes.getD 0 []) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem slash_2 : slashOk slashThrough (slashShapes.getD 1 []) = true := by decide +kernel
theorem slash_shapes : ∀ w ∈ slashShapes, w = slashShapes.getD 0 [] ∨ w = slashShapes.getD 1 [] := by decide +kernel
theorem slash_kept (T : Tidy' S) (Y : SystemDoes S) : Kept H N vault S Tx K Q 0 slash :=
  aside_kept (Ks := slashKs) (by decide) (by decide) (fun B r => by rw [count_is (N := 12) (by decide +kernel) B r]; decide)
    (endsAs_stages T Y (h := slash) (ps := slashApart) (by decide) (by decide +kernel) ⟨_, _, _, rfl⟩ (J := slashJ) (n := 12000) [slashPast, slashThrough]
      (fun x => (Runs.either (i := 19) (by decide +kernel) x).elim (⟨slashPast, List.mem_cons_self, ·⟩) (⟨slashThrough, List.mem_cons_of_mem _ List.mem_cons_self, ·⟩))
      fun y hy w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl <;> rcases slash_shapes w hw with rfl | rfl
        · exact slash_past_1
        · exact slash_past_2
        · exact slash_1
        · exact slash_2)

#assert_std_axioms slash_kept
end SolanaLift.Vault.Stakers
