-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.WalletBook.Hash

/-!
# The guardian schedule's internal nodes

Region 21 prepends the 12-byte node tag to two 32-byte child digests. Every
digest word therefore starts four bytes into a lane of the Keccak rate block.
-/

namespace PanZk.Zkvm.WalletBook

open PanZk.Zkvm.MlDsaBook (wd spongeC)
open PanZk.Zkvm.SemBookWP (Heap)
open PanZk.Zkvm.SolanaSquared.Book (Word Dg)
open PanZk.Bushel.PqSmartWallet (le le_length)
open PanZk.Bushel.GuardedWallet (keccakNum keccakPad nodeBytes nodeTag)
open PanZk.Bushel.PqQuorumWallet (dgN)

set_option autoImplicit false

/-- The rate block supplied by `climbProg` to region 1. -/
def nodeBlock (l r : Dg) : List Word :=
  [0x2f31762f72747170#64, (l.a <<< 32) ^^^ 0x65646f6e#64,
    (l.a >>> 32) ^^^ (l.b <<< 32), (l.b >>> 32) ^^^ (l.c <<< 32),
    (l.c >>> 32) ^^^ (l.d <<< 32), (l.d >>> 32) ^^^ (r.a <<< 32),
    (r.a >>> 32) ^^^ (r.b <<< 32), (r.b >>> 32) ^^^ (r.c <<< 32),
    (r.c >>> 32) ^^^ (r.d <<< 32), (r.d >>> 32) ^^^ 0x0000000100000000#64] ++
  List.replicate 6 0#64 ++ [0x8000000000000000#64]

def nodeWords (l r : Dg) : List Word := nodeBlock l r ++ List.replicate 8 0#64

private theorem node_first (x : Word) :
    le 8 ((x <<< 32) ^^^ 0x65646f6e#64).toNat = [110,111,100,101] ++ le 4 x.toNat := by
  rw [BitVec.xor_comm]
  exact le_across 4 (by decide) 0x65646f6e00000000#64 x

private theorem node_middle (x y : Word) :
    le 8 ((x >>> 32) ^^^ (y <<< 32)).toNat =
      le 4 (x.toNat / 256 ^ 4) ++ le 4 y.toNat := le_across 4 (by decide) x y

private theorem node_last (x : Word) :
    le 8 ((x >>> 32) ^^^ 0x0000000100000000#64).toNat =
      le 4 (x.toNat / 256 ^ 4) ++ [1,0,0,0] := le_across 4 (by decide) x 1#64

theorem nodeBlock_bytes (l r : Dg) :
    ((nodeBlock l r).flatMap fun w => le 8 w.toNat) =
      keccakPad (nodeBytes (dgNat l) (dgNat r)) := by
  have len : (nodeBytes (dgNat l) (dgNat r)).length = 76 := by
    simp only [nodeBytes, List.length_append, le_length]
    rfl
  have head : nodeTag = le 8 0x2f31762f72747170 ++ [110,111,100,101] := by decide
  have tail : [1,0,0,0] ++
      ((List.replicate 6 0#64).flatMap fun w => le 8 w.toNat) ++ le 8 0x8000000000000000 =
        [1] ++ List.replicate 58 0 ++ [0x80] := by decide
  have split32 (d : Dg) : le 32 (dgNat d) =
      (le 4 d.a.toNat ++ le 4 (d.a.toNat / 256^4)) ++
      (le 4 d.b.toNat ++ le 4 (d.b.toNat / 256^4)) ++
      (le 4 d.c.toNat ++ le 4 (d.c.toNat / 256^4)) ++
      (le 4 d.d.toNat ++ le 4 (d.d.toNat / 256^4)) := by
    rw [le32_dgNat, le_split 4 4, le_split 4 4, le_split 4 4, le_split 4 4]
  unfold keccakPad
  rw [len, if_neg (by decide), show 136 - 1 - 76 % 136 - 1 = 58 by decide]
  simp only [List.append_assoc] at tail
  simp only [nodeBlock, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, node_first, node_middle, node_last]
  simp only [nodeBytes, head, split32, List.append_assoc, BitVec.toNat_ofNat,
    show 0x8000000000000000 % 2^64 = 0x8000000000000000 by decide,
    show 0x2f31762f72747170 % 2^64 = 0x2f31762f72747170 by decide, tail]

/-- The output read from the sponge is the tree node that the release verifier hashes. -/
theorem spongeC_node {mem : Heap} {o ret : Word} (l r : Dg)
    (h : spongeC mem 0#64 1#64 (nodeWords l r ++ [0#64, 0#64, o]) ret) :
    dgN (keccakNum (nodeBytes (dgNat l) (dgNat r))) =
      ⟨wd mem o 0, wd mem o 1, wd mem o 2, wd mem o 3⟩ :=
  spongeC_keccak (o := o) (ret := ret) (mem := mem) (nodeBytes (dgNat l) (dgNat r)) (nodeBlock l r) rfl (nodeBlock_bytes l r) h

#assert_std_axioms nodeBlock_bytes spongeC_node

end PanZk.Zkvm.WalletBook
