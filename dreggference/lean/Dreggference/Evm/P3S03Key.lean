-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.P3S03Graph
import Dreggference.Evm.Dsl

/-!
# The S03 key

Keccak-256 of the tag `DWWP3S03`, role 3, the profile label, the log inverse rate 8 and the bytes
of the graph (`P3S03Graph.encode`). The S03 router and AIR are linked to it, so it changes with
the graph.
-/
namespace Dreggference.Evm.P3S03Key
set_option autoImplicit false

def preimage : ByteArray :=
  (("DWWP3S03".toUTF8.push 3) ++
    "Pool5/Poly64-192/Keccak256/23/104/4/2/4/ood1/pow0/salt8/fold6/".toUTF8).push 8 ++
      P3S03Graph.encode

def key : Nat := (keccak256Word preimage.data.toList).toNat

end Dreggference.Evm.P3S03Key
