import Dsig.Emit.Aes128GcmPtTeeth

/-!
# Teeth of the round gates, booleanity and key pulls of the plaintext descriptor

Five more tampered witnesses for `aes128GcmPtDescriptor 2 1` (see `Dsig.Emit.Aes128GcmPtTeeth`):
the MixColumns, last-round and `a_0 ⊕ a_1` gates of `ctr`, the booleanity of a `ctr` bit column,
and the pull that puts the key of `aes` into row `0` of `rk`. Nothing is disclosed.
-/

namespace Dsig.Emit.Aes128Gcm.PtTeeth

open Dsig.Emit.RealCrypto Dsig.Emit.Aes128Gcm Dsig.Emit.Aes128Gcm.Teeth

/- Round 4 of the block leaves a state with bit 0 flipped; later rounds continue from it. Only the
MixColumns gate `e_mc0` (row 4) fails. -/
#guard toothOk [] { state := fun _ r s => if r == 4 then flip0 s 0 else s } (ptWithoutGate "e_mc0") ptWrong

/- Round 10 leaves a keystream block with bit 0 flipped, and the plaintext follows it. Only the
last-round gate `e_fr0` (row 10) fails. -/
#guard toothOk [] { state := fun _ r s => if r == 10 then flip0 s 0 else s } (ptWithoutGate "e_fr0") ptWrong

/- The column `ed0` holds `1` on the padding row `12`, where the S-box outputs are `0`. Only the
gate `e_d0`, which holds on every row, fails. -/
#guard toothOk [] { cells := [(ctrT, bitCol "ed" 0, 12, 1)] } (ptWithoutGate "e_d0")
  fun a => !ptWrong a && (a ctrT (bitCol "ed" 0) 12).val == 1

/- The column `pt0` holds `2` on the padding row `14`, where no other constraint reads it. Only its
booleanity gate `cb_pt0` fails; the extracted plaintext is GCTR of the ciphertext. -/
#guard toothOk [] { cells := [(ctrT, bitCol "pt" 0, 14, 2)] } (ptWithoutGate "cb_pt0")
  fun a => !ptWrong a && (a ctrT (bitCol "pt" 0) 14).val == 2

/- Row `0` of `rk`, and the key of row `0` of `ctr`, hold the key with bit 0 flipped; the block is
encrypted under it. Only the pull `rk_r0` (the key of `aes` into `rk`) fails. -/
#guard toothOk []
  { key := fun _ r k => if r == 0 then flip0 k 0 else k
    cells := [(rkT, bitCol "rk" 0, 0, pKey.getD 0 0 ^^^ 1)] }
  (ptWithoutPull "rk_r0") ptWrong

end Dsig.Emit.Aes128Gcm.PtTeeth
