-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.CpiJoinSound

namespace PanZk.Zkvm.SolanaSquared.CpiJoin
open PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.Fold

set_option autoImplicit false

/-- Recover the same salt in the payment and route checks of an
accepted join. Both gains and the transaction come from the guest
statement whose words the policy child matched. -/
theorem payment_of_join {H : Comp} {Q : Asked} {sponge : SpongeRel} {mem : Heap}
    (hs : IsComp H Q sponge) (l r : Nat) (s : SRec)
    (run : BookSem (bookFor l r) mem sponge s) (region : s.region = 9#64) (ok : s.status = 0#64) :
    let rv := stated mem (mem 0#64).1
    ∃ salt, Paid H Q (l + r) (recAt mem 4#64) (mem 1#64).2 (mem 1#64).1
      (rv (nameWords + outsAt + 1)) (rv (nameWords + outsAt + 2)) salt ∧
      Routed H Q (mem 1#64).2 (recAt mem 2#64) salt
        (dgS rv (nameWords + (outsAt + 9))) (dgS rv (nameWords + (outsAt + 3)))
        (blocksAt mem 6#64 l) (blocksAt mem (BitVec.ofNat 64 (6 + 2 * l)) r) := by
  obtain ⟨_, _, _, _, _, _, _, _, pair, _⟩ := (cpi_join_book_sound hs l r s run region ok).agrees
  exact pair

#assert_std_axioms payment_of_join

end PanZk.Zkvm.SolanaSquared.CpiJoin
