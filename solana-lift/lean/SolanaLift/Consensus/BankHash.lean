import SolanaLift.Consensus.Sha256
import PanZk.Solana.BankSlab

/-!
# The bank hash the circuits prove is the runtime specification's

`Svm.SlotBank.bankHash b blockhash`, for a slot that crosses no hard fork, is
`Sha256.hash (Sha256.hash (b.parentBankHash ++ Bytes.le 8 b.signatureCount ++ blockhash) ++ b.lthash)`
(`Svm/Spec/Block.lean`). `bankHash_eq` proves that byte string is `PanZk.Solana.BankSlab.bankHash`
of the same parent hash, signature count and blockhash and of the lattice vector whose coordinate
`i` is the `i`-th little-endian `u16` of `b.lthash` (`lanes`): the function `bankCircuit_sound`,
`stepCircuit_sound` and the fold's Join are stated against. With
`SolanaLift.Consensus.Hash.lattice_eq` (each coordinate of `Blake3.lattice` is the lane `Svm`'s
`LtHash.ofAccount` adds) this makes the bank hash of the consensus circuits the runtime
specification's, up to the hard-fork count, which the circuits do not hash (see
`SolanaLift.Consensus.Block`, which refuses a block that crosses one).
-/

namespace SolanaLift.Consensus.BankHash

open SolanaLift.Consensus.Sha256 (bytes hash_eq get!_data bytes_le)
open PanZk.Solana.BankSlab (Raw serialize bankHash le64)

set_option autoImplicit false

/-- Coordinate `i` of a 2048-byte lattice vector: its `i`-th little-endian `u16`. -/
def lanes (v : ByteArray) : Raw := fun i =>
  ⟨((v.get! (2 * i.val)).toNat + 256 * (v.get! (2 * i.val + 1)).toNat) % 65536, Nat.mod_lt _ (by decide)⟩

theorem bytes_append (a b : ByteArray) : bytes (a ++ b) = bytes a ++ bytes b := by
  simp [bytes, ByteArray.data_append]

theorem leBytes_eq : ∀ (k v : Nat),
    PanZk.Solana.leBytes k v = (List.range k).map fun p => UInt8.ofNat (v / 256 ^ p % 256)
  | 0, _ => rfl
  | k + 1, v => by
    rw [PanZk.Solana.leBytes, leBytes_eq k (v / 256), List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, Function.comp_def, Nat.pow_zero, Nat.div_one,
      Nat.div_div_eq_div_mul, Nat.pow_succ']

theorem le64_eq (sig : Nat) (h : sig < 2 ^ 64) : le64 (UInt64.ofNat sig) = bytes (Svm.Bytes.le 8 sig) := by
  rw [le64, bytes_le, leBytes_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt h]

theorem serialize_lanes (v : ByteArray) (h : v.size = 2048) : serialize (lanes v) = bytes v := by
  have len : (bytes v).length = 2048 := by simp [bytes, ← h]
  apply List.ext_getElem
  · rw [PanZk.Solana.BankSlab.serialize_length, len]
  · intro j h1 h2
    have b0 := (v.get! j).toNat_lt
    have byte (q : Nat) (hq : q < 2048) : v.get! q = (bytes v)[q]'(by omega) := by
      rw [get!_data, List.getElem?_eq_getElem (by omega)]; rfl
    simp only [serialize, List.getElem_ofFn, lanes]
    rw [← byte j (by omega)]
    have e0 := (v.get! (2 * (j / 2))).toNat_lt
    have e1 := (v.get! (2 * (j / 2) + 1)).toNat_lt
    apply UInt8.toNat_inj.1
    rw [UInt8.toNat_ofNat']
    rcases Nat.mod_two_eq_zero_or_one j with ev | od
    · rw [ite_eq_left ev, show 2 * (j / 2) = j by omega]
      omega
    · rw [ite_eq_right (by omega), show 2 * (j / 2) + 1 = j by omega]
      omega

/-- **The bank hash.** For a parent bank hash, a signature count below `2^64`, a blockhash and a
2048-byte lattice vector, the hash `Svm` computes from them is `BankSlab.bankHash`. -/
theorem bankHash_eq (parent blockhash lthash : ByteArray) (sig : Nat) (hs : sig < 2 ^ 64)
    (hl : lthash.size = 2048) :
    bytes (Svm.Crypto.Sha256.hash
        (Svm.Crypto.Sha256.hash (parent ++ Svm.Bytes.le 8 sig ++ blockhash) ++ lthash)) =
      bankHash (bytes parent) (UInt64.ofNat sig) (bytes blockhash) (lanes lthash) := by
  rw [hash_eq, bytes_append, hash_eq, bytes_append, bytes_append, bankHash, le64_eq sig hs,
    serialize_lanes lthash hl]

end SolanaLift.Consensus.BankHash
