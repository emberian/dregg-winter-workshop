-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryQuorumCert1024.Verify
import PanZk.Zkvm.DirectoryQuorumCert1024.Ntt56
import PanZk.Zkvm.DirectoryEditChild.Preimage

/-!
# The certificate's scheme: twelve-round hashes and the transform

`certX : Scheme qC 255` is the scheme `quorum_sig.rs` implements: `K = L = 11`, weight 32,
`B∞ = 2^52 - 1`, the cap `256^8`, candidates of 56 bits. Its hashes are TurboSHAKE256 of twelve rounds
with domain byte `0x1F` (`DirectoryEditChild.ts12State` over `keccakP12Perm`), every input a whole number
of words, and `decode` is `invNtt56`: the key and the matrix are stored transformed.

* `xofA rho r s`: the 272 words squeezed after `"DRGQSIG/A/v1" ‖ rho ‖ (s | r << 8)`. `Expand`
  (`expandA`) takes each word's low 56 bits, refuses the seed if one of the 272 is at or above `qC`, and
  keeps the first 256.
* `ballBytes c̃`: the 272 bytes squeezed after `"DRGQSIG/BALL/v1" ‖ c̃`.
* `vkDigest rho beta² b̂`: four words of `"DRGQSIG/VK/v1" ‖ rho ‖ beta² (two words) ‖ b̂`.
* `chal dig pool ctr msg w`: four words of `"DRGQSIG/C/v1" ‖ dig ‖ pool ‖ ctr ‖ msg ‖ w`.
* `receipt5`: the message of an issuance certificate,
  `"DRGTOPRF/ISSUED/v5" ‖ key_commit ‖ name ‖ pk ‖ digest`, four words.

`certX_accept_iff` is `cert_accept_iff` at `certX`: `certVerify certX` accepts exactly `Accepts certX`.
A seed, a digest, a message and a challenge seed are lists of four words; a tag is sixteen bytes, two
words.
-/

namespace PanZk.Zkvm.QuorumCert

open PanZk.Zkvm.SolanaSquared.Book (Word Permutation)
open PanZk.Zkvm.SolanaSquared.DirectoryEditChild (keccakP12Perm ts12State leBytesN strBytes)

set_option autoImplicit false

/-- Words as bytes, eight a word, the low byte first. -/
def wordsBytes (ws : List Nat) : List UInt8 := ws.flatMap fun w => leBytesN 8 (BitVec.ofNat 64 w)

/-- The rate words of the state `st` and of `n - 1` further permutations of it: `17 n` words. -/
def xofWords (P : Permutation) : Nat → List Word → List Word
  | 0, _ => []
  | n + 1, st => st.take 17 ++ xofWords P n (P st)

def tagA : List Nat := [0x2f47495351475244, 0x31762f41]
def tagBall : List Nat := [0x2f47495351475244, 0x31762f4c4c4142]
def tagVk : List Nat := [0x2f47495351475244, 0x31762f4b56]
def tagC : List Nat := [0x2f47495351475244, 0x31762f43]

#guard wordsBytes tagA == strBytes "DRGQSIG/A/v1" ++ [0, 0, 0, 0]
#guard wordsBytes tagBall == strBytes "DRGQSIG/BALL/v1" ++ [0]
#guard wordsBytes tagVk == strBytes "DRGQSIG/VK/v1" ++ [0, 0, 0]
#guard wordsBytes tagC == strBytes "DRGQSIG/C/v1" ++ [0, 0, 0, 0]

/-- Twelve-round TurboSHAKE256 of whole words: the state after the message is absorbed. -/
def ts12Words (ws : List Nat) : List Word := ts12State keccakP12Perm 0x1F (wordsBytes ws)

/-- Its first four words. -/
def ts12Digest (ws : List Nat) : List Nat := ((ts12Words ws).take 4).map BitVec.toNat

/-- The polynomials' coefficients one after another. -/
def flatPolys (v : List (List Nat)) : List Nat := v.flatMap id

/-- **The certificate's scheme.** -/
def certX : Scheme qC 255 where
  rows := 11
  cols := 11
  kappa := 32
  binf := 2 ^ 52 - 1
  cap := 2 ^ 64
  candBits := 56
  xofA := fun rho r s =>
    (xofWords keccakP12Perm 16 (ts12Words (tagA ++ rho ++ [s + 256 * r]))).map BitVec.toNat
  ballBytes := fun ct =>
    ((xofWords keccakP12Perm 2 (ts12Words (tagBall ++ ct))).flatMap (leBytesN 8)).map UInt8.toNat
  decode := fun p => (invNtt56 p.toArray).toList
  vkDigest := fun rho beta2 b =>
    ts12Digest (tagVk ++ rho ++ [beta2 % 2 ^ 64, beta2 / 2 ^ 64] ++ flatPolys b)
  chal := fun dig pool ctr msg w => ts12Digest (tagC ++ dig ++ [pool, ctr] ++ msg ++ flatPolys w)

/-- **The verifier accepts exactly what `Accepts` says**, for the certificate's scheme. -/
theorem certX_accept_iff (vk : Vk) (msg : List Nat) (σ : Sig) :
    certVerify certX vk msg σ = true ↔ Accepts certX vk msg σ :=
  cert_accept_iff certX vk msg σ

/-- The message an issuance certificate signs. -/
def receipt5 (keyCommit name pk digest : List UInt8) : List Nat :=
  ((ts12State keccakP12Perm 0x1F
    (strBytes "DRGTOPRF/ISSUED/v5" ++ keyCommit ++ name ++ pk ++ digest)).take 4).map BitVec.toNat

/-- A key whose `b̂` is not eleven polynomials is refused, whatever the signature: the first conjunct
of `Accepts`. -/
#tooth tooth_short_key : ¬ Accepts certX ⟨[0, 0, 0, 0], 0, []⟩ [0, 0, 0, 0] ⟨0, 0, [], [], []⟩ :=
  fun h => absurd h.1.1 (by decide)

end PanZk.Zkvm.QuorumCert

#assert_std_axioms PanZk.Zkvm.QuorumCert.certX_accept_iff PanZk.Zkvm.QuorumCert.tooth_short_key
