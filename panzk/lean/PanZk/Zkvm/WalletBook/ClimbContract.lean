-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.WalletBook.Program
import PanZk.Bushel.PqQuorumWalletBook

/-! # Schedule paths checked by wallet region 21 -/

namespace PanZk.Zkvm.WalletBook

open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book (dgAt)
open PanZk.Bushel.GuardedWallet (word climb keccakNum)
open PanZk.Bushel.PqQuorumWallet (dgN)

set_option autoImplicit false

/-- A successful climb supplies a path of 32-byte siblings from the carried node at
the carried index, in a level of the given width, to the carried schedule root. -/
def climbC : RegionContract := fun _ _ width cs _ =>
  ∀ (h r : Nat), h < word → r < word → dgAt cs 1 = dgN h → dgAt cs 5 = dgN r →
    ∃ os : List Nat, (∀ o ∈ os, o < word) ∧
      climb keccakNum os (cs.getD 0 0#64).toNat width.toNat h = some r

end PanZk.Zkvm.WalletBook
