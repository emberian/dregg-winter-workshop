-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.StakersAside

/-! # `share` leaves the vault's books as they are -/

namespace SolanaLift.Vault.Stakers
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit PanZk.Zkvm.SolanaSquared.Book Crossing Life

set_option autoImplicit false

variable {S : Runtime} {Tx : Acc → Prop} {K : List UInt8 → Nat → UInt64} {Q : Asked} {H : Comp} {N : Native Unit} {vault : Dg}

set_option maxRecDepth 100000 in
theorem share_past_1 : shareOk sharePast (shareShapes.getD 0 []) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem share_past_2 : shareOk sharePast (shareShapes.getD 1 []) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem share_1 : shareOk shareThrough (shareShapes.getD 0 []) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem share_2 : shareOk shareThrough (shareShapes.getD 1 []) = true := by decide +kernel
theorem share_shapes : ∀ w ∈ shareShapes, w = shareShapes.getD 0 [] ∨ w = shareShapes.getD 1 [] := by decide +kernel
theorem share_kept (T : Tidy' S) (Y : SystemDoes S) : Kept H N vault S Tx K Q 0 share :=
  aside_kept (Ks := shareKs) (by decide) (by decide) (fun B r => by rw [count_is (N := 12) (by decide +kernel) B r]; decide)
    (endsAs_stages T Y (h := share) (ps := shareApart) (by decide) (by decide +kernel) ⟨_, _, _, rfl⟩ (J := shareJ) (n := 12000) [sharePast, shareThrough]
      (fun x => (Runs.either (i := 24) (by decide +kernel) x).elim (⟨sharePast, List.mem_cons_self, ·⟩) (⟨shareThrough, List.mem_cons_of_mem _ List.mem_cons_self, ·⟩))
      fun y hy w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl <;> rcases share_shapes w hw with rfl | rfl
        · exact share_past_1
        · exact share_past_2
        · exact share_1
        · exact share_2)

#assert_std_axioms share_kept
end SolanaLift.Vault.Stakers
