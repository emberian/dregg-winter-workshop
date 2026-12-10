import Dsig.Emit.Aes128GcmPtFalsifiers

/-!
# Falsifiers of the round gates, booleanity and key pulls of the plaintext descriptor

More tampered witnesses for `aes128GcmPtDescriptor 2 1` (see `Dsig.Emit.Aes128GcmPtFalsifiers`): the
MixColumns, last-round and `a_0 ⊕ a_1` gates of `ctr`, the IV branch of its counter gate, the
booleanity of the plaintext bits, and the two pulls that fill `rk` from `aes`. Nothing is
disclosed. Each leaves the extracted plaintext other than GCTR of the ciphertext.

The booleanity of `k`, `et`, `ed` and `eo` has no falsifier of its own: a non-bit value there also
breaks an XOR gate that reads it as a bit, so it cannot be isolated.
-/

namespace Dsig.Emit.Aes128Gcm.PtFalsifiers

open Dsig.Emit.RealCrypto Dsig.Emit.Aes128Gcm Dsig.Emit.Aes128Gcm.Falsifiers

/- Round 4 of the block leaves a state with bit 0 flipped; later rounds continue from it. Only the
MixColumns gate `e_mc0` (row 4) fails. -/
def kat_Aes128GcmPtFalsifiersGates_1 : Unit → Bool := fun _ => decide (falsifierOk [] { state := fun _ r s => if r == 4 then flip0 s 0 else s } (ptWithoutGate "e_mc0") ptWrong)

/- Round 10 leaves a keystream block with bit 0 flipped, and the plaintext follows it. Only the
last-round gate `e_fr0` (row 10) fails. -/
def kat_Aes128GcmPtFalsifiersGates_2 : Unit → Bool := fun _ => decide (falsifierOk [] { state := fun _ r s => if r == 10 then flip0 s 0 else s } (ptWithoutGate "e_fr0") ptWrong)

/- Round 3 adds `1` to the `ed` byte 0 (`a_0 ⊕ a_1` of output byte 0), and its output follows
MixColumns with that `ed`; later rounds continue from it. Only the gate `e_d0` (row 3) fails. -/
def kat_Aes128GcmPtFalsifiersGates_3 : Unit → Bool := fun _ => decide (falsifierOk [] { dDelta := fun _ r => if r == 3 then flip0 zeroBlock 0 else zeroBlock }
  (ptWithoutGate "e_d0") ptWrong)

/-- The keystream block and a plaintext byte `i` whose bit 0 and keystream bit 0 are `0` and whose
ciphertext bit 1 is `1`. -/
def ksBlk : List Nat := aesEncrypt pKey (ctrBlock pIv 2)
def cbIdx : Nat := ((List.range 13).find? fun i =>
  !(pPt.getD i 0).testBit 0 && !(ksBlk.getD i 0).testBit 0 && (pCt.getD i 0).testBit 1).getD 99

def kat_Aes128GcmPtFalsifiersGates_4 : Unit → Bool := fun _ => decide (cbIdx < 13)

/- Plaintext byte `cbIdx` carries `2` in bit 0 and bit 1 flipped: `2 · 1 + 0 · 2` replaces
`0 · 1 + 1 · 2` in `c_ct`, so the ciphertext gate holds. Only the booleanity gate of bit 0 fails,
and the extracted plaintext (which reads `2` as bit `0`) differs from GCTR in bit 1. -/
def kat_Aes128GcmPtFalsifiersGates_5 : Unit → Bool := fun _ => decide (falsifierOk []
  { cells := [(ctrT, bitCol "pt" (8 * cbIdx), 10, 2),
              (ctrT, bitCol "pt" (8 * cbIdx + 1), 10, leBit pPt (8 * cbIdx + 1) ^^^ 1)] }
  (ptWithoutGate s!"cb_pt{8 * cbIdx}") ptWrong)

/- Row `0` of `rk`, and the key of row `0` of `ctr`, hold the key with bit 0 flipped; the block is
encrypted under it. Only the pull `rk_r0` (the key of `aes` into `rk`) fails. -/
def kat_Aes128GcmPtFalsifiersGates_6 : Unit → Bool := fun _ => decide (falsifierOk []
  { key := fun _ r k => if r == 0 then flip0 k 0 else k
    cells := [(rkT, bitCol "rk" 0, 0, pKey.getD 0 0 ^^^ 1)] }
  (ptWithoutPull "rk_r0") ptWrong)

/- Row `5` of `rk`, and the key of row `5` of `ctr`, hold round key `5` with bit 0 flipped; the
block is encrypted under it. Only the pull `rk_rnd` (round keys `1 .. 10` of `aes` into `rk`)
fails. -/
def kat_Aes128GcmPtFalsifiersGates_7 : Unit → Bool := fun _ => decide (falsifierOk []
  { key := fun _ r k => if r == 5 then flip0 k 0 else k
    cells := [(rkT, bitCol "rk" 0, 5, (roundKey pKey 5).getD 0 0 ^^^ 1)] }
  (ptWithoutPull "rk_rnd") ptWrong)

/-- The IV with bit 0 of byte 0 flipped. -/
def pIvFlip : List Nat := flip0 pIv 0

/- The public IV of `ctr` has bit 0 flipped while the block encrypts the IV of `aes`. Only the IV
branch of the counter gate, `c_in0`, fails; on the weakened descriptor the statement with the
flipped IV in `ctr` is accepted and the extracted plaintext is not GCTR under that IV. -/
def kat_Aes128GcmPtFalsifiersGates_8 : Unit → Bool := fun _ => decide (falsifierOk [] { cells := [(ctrT, bitCol "iv" 0, 0, leBit pIvFlip 0)] } (ptWithoutGate "c_in0")
  fun a => leBit pIvFlip 0 != leBit pIv 0 && ptOf 2 1 a a pCt.length != gctr (keyOf 2 a a) pIvFlip pCt)

/-- The checks above, run compiled by `lake exe dsig-kats` (`KatMain.lean`), not at elaboration. -/
def kats_Aes128GcmPtFalsifiersGates : List (String × (Unit → Bool)) := [
  ("kat_Aes128GcmPtFalsifiersGates_1", kat_Aes128GcmPtFalsifiersGates_1),
  ("kat_Aes128GcmPtFalsifiersGates_2", kat_Aes128GcmPtFalsifiersGates_2),
  ("kat_Aes128GcmPtFalsifiersGates_3", kat_Aes128GcmPtFalsifiersGates_3),
  ("kat_Aes128GcmPtFalsifiersGates_4", kat_Aes128GcmPtFalsifiersGates_4),
  ("kat_Aes128GcmPtFalsifiersGates_5", kat_Aes128GcmPtFalsifiersGates_5),
  ("kat_Aes128GcmPtFalsifiersGates_6", kat_Aes128GcmPtFalsifiersGates_6),
  ("kat_Aes128GcmPtFalsifiersGates_7", kat_Aes128GcmPtFalsifiersGates_7),
  ("kat_Aes128GcmPtFalsifiersGates_8", kat_Aes128GcmPtFalsifiersGates_8)
]

end Dsig.Emit.Aes128Gcm.PtFalsifiers
