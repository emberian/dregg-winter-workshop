import SolanaLift.Consensus.Hash
import Svm.Spec.Hash.LtHash

/-!
# One account's lattice hash: the circuits' and the runtime specification's

`Svm.LtHash.ofAccount key a` is the 2048-byte hash a live account adds to the accounts lattice
hash. `ofAccount_lane` proves its `i`-th little-endian `u16` is `PanZk.Solana.Blake3.lattice` of
the same preimage at `i`, the coordinate the lattice circuits add (`LatticeSlab.termCircuit_sound`,
`BankStep.stepCircuit_sound`). `solana-lift`'s `SolanaLift.Refine.image_ofSvm` states that preimage
is `PanZk.Solana.image (keyOf key) (ofSvm a)`, so rewriting by it gives the statement over the
consensus side's accounts; that module imports Svm's executable runtime and is built where
`solana-lift` builds it.
-/

namespace SolanaLift.Consensus.LtHash

open SolanaLift.Consensus.Hash (bytes lattice_eq)

set_option autoImplicit false

/-- What `Svm.LtHash.ofAccount` hashes for a live account. -/
def preimage (key : Svm.Pubkey) (a : Svm.Account) : ByteArray :=
  Svm.Bytes.le 8 a.lamports ++ a.data ++ ByteArray.mk #[if a.executable then 1 else 0] ++ a.owner.bytes ++
    key.bytes

theorem preimage_pos (key : Svm.Pubkey) (a : Svm.Account) : 0 < (preimage key a).size := by
  simp only [preimage, ByteArray.size_append, Svm.Bytes.le, Svm.storeLE_size, Svm.Bytes.zeros,
    Svm.Bytes.size_mk, Array.size_replicate]
  omega

/-- **The lattice hash of one account.** For a live account whose hashed bytes are fewer than
`2^74`, lane `i` of `Svm.LtHash.ofAccount key a` is `Blake3.lattice` of its preimage at `i`. -/
theorem ofAccount_lane (key : Svm.Pubkey) (a : Svm.Account) (live : a.lamports ≠ 0)
    (small : (preimage key a).size ≤ 1024 * 2 ^ 64) (i : Fin 1024) :
    ((Svm.LtHash.ofAccount key a).get! (2 * i.val)).toNat +
        256 * ((Svm.LtHash.ofAccount key a).get! (2 * i.val + 1)).toNat =
      (PanZk.Solana.Blake3.lattice (bytes (preimage key a)) i).val := by
  rw [lattice_eq _ (preimage_pos key a) small i, Svm.LtHash.ofAccount, ite_eq_right live, Svm.LtHash.size]
  rfl

end SolanaLift.Consensus.LtHash
