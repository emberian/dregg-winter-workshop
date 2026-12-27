-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Solana.Blake3
import PanZk.Bushel.GuardedWallet
import PanZk.Zkvm.SolanaSquaredBook.Commit

/-! A leaf of the BLAKE3 trie in `panzk_unimodular_clearing::Aside`. Paths begin at the root.
Every branch uses the corresponding bit of the hashed place, most significant bit first in each byte. -/
namespace PanZk.Zkvm.FrozenAside
open SolanaSquared.Book
open PanZk.Bushel.PqSmartWallet (le)
open PanZk.Bushel.GuardedWallet (digest50 num)

set_option autoImplicit false

def bytes (x : Dg) := le 32 x.nat
def framed (label : String) (parts : List (List UInt8)) := dgOf (num (digest50 label parts))
def hash (label : String) (b : List UInt8) := dgOf (num (PanZk.Solana.Blake3.hash (label.toUTF8.data.toList ++ b)))

def root (key : Dg) (data : List UInt8) (siblings : List Dg) : Dg :=
  let place := hash "SSQPLACE" (le 50 key.nat)
  let leaf := hash "SSQLEAF1" (bytes place ++ bytes (hash "SSQVALUE" data))
  siblings.zipIdx.foldr (fun (other, i) acc =>
    hash "SSQNODE1" (if place.nat.testBit (8 * (i / 8) + (7 - i % 8)) then bytes other ++ bytes acc else bytes acc ++ bytes other)) leaf

end PanZk.Zkvm.FrozenAside
