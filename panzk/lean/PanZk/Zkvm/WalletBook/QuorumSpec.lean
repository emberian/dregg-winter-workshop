-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Bushel.PqQuorumWalletBook

/-!
# What a walk of the device list establishes

After a prefix with digest `acc` and `c` signatures, the remaining `n` device blocks
take the digest to `goal`. The positions of the signatures in this suffix are distinct.
In a poster's walk the only position that may contribute is `far`.
-/

namespace PanZk.Zkvm.WalletBook

open PanZk.Zkvm.SolanaSquared.Book (Word Dg Comp Asked ChainIn chainFrom)
open PanZk.Bushel.PqSmartWallet (Bytes)
open PanZk.Bushel.PqQuorumWallet (dgB pq signedBytes)

set_option autoImplicit false

def SignedList (H : Comp) (Q : Asked) (n : Word) (acc goal : Dg) (c need : Word)
    (d : Dg) (far : Word) (alone : Bool) : Prop :=
  ∃ ds : List Dg, ds.length = n.toNat ∧ ChainIn H Q acc ds ∧ chainFrom H acc ds = goal ∧
    ∃ idxs : List Nat, idxs.Nodup ∧ need.toNat ≤ c.toNat + idxs.length ∧
      ∀ i ∈ idxs, (alone = true → i = far.toNat) ∧
        ∃ dev, ds[i]? = some dev ∧ ∀ name : Bytes, name.length = 32 → dgB name = dev →
          ∃ a, pq.sv name (signedBytes d) a = true

/-- A new keyset opens to two thresholds in range and a device list of the stated length. -/
def NewKeys (H : Comp) (Q : Asked) (keys d : Dg) : Prop :=
  ∃ q : Dg, 1#64 ≤ q.a ∧ q.a ≤ q.c ∧ 1#64 ≤ q.b ∧ q.b ≤ q.c ∧
    Q Dg.zero ⟨q.a, q.b, q.c, 0#64⟩ ∧
    SignedList H Q q.c (H Dg.zero ⟨q.a, q.b, q.c, 0#64⟩) keys 0#64 0#64 d 0#64 false

end PanZk.Zkvm.WalletBook
