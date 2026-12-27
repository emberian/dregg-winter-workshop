-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryQuorumCert1024.Concrete

/-!
# The twelve-round hash of whole words

`Concrete` hashes lists of words (`ts12Words ws = ts12State keccakP12Perm 0x1F (wordsBytes ws)`); the
regions pass region `17` the words themselves, with the padding laid as words. Here the two agree.

* `pad_words`: for a message of whole words whose count is `r` modulo 17, the padded message as
  words is the message's words and then `padTail r`: the word `0x1F`, `15 - r` words of zero and the
  word `2^63`. The tail's bytes are evaluated by the kernel for the three counts the certificate has
  (`r = 2`: the key; `r = 6`: the challenge, and the challenge's bytes; `r = 7`: a stream's seed).
* `ts12State_words`: so the state after such a message is the sponge's absorption of those words.
* `absorb_one_block`, `ts12State_one_block`: a message of one block gives one permutation of the
  block with eight words of zero after it, which is the state region `26` and region `30` start their
  streams from.
-/

namespace PanZk.Zkvm.QuorumCert

open PanZk.Zkvm.SolanaSquared.Book (Word Permutation)
open PanZk.Zkvm.SolanaSquared.DirectoryEditChild (ts12State ts12Pad ts12AbsorbLoop bytesToWords
  bytesToWords_cons bytesToWords_nil leBytesN leBytesN_length bytesNat bytesNat_leBytesN
  ts12AbsorbLoop_cons ts12AbsorbLoop_nil)

set_option autoImplicit false

/-- Words as bytes, eight a word, the low byte first. -/
def wordsLe (ws : List Word) : List UInt8 := ws.flatMap (leBytesN 8)

theorem wordsLe_cons (w : Word) (ws : List Word) : wordsLe (w :: ws) = leBytesN 8 w ++ wordsLe ws := by
  unfold wordsLe
  rw [List.flatMap_cons]

theorem wordsLe_append (a b : List Word) : wordsLe (a ++ b) = wordsLe a ++ wordsLe b := by
  unfold wordsLe
  rw [List.flatMap_append]

theorem wordsBytes_eq : ∀ ws : List Nat, wordsBytes ws = wordsLe (ws.map (BitVec.ofNat 64))
  | [] => rfl
  | w :: ws => by
    have e : wordsBytes (w :: ws) = leBytesN 8 (BitVec.ofNat 64 w) ++ wordsBytes ws := by
      unfold wordsBytes
      rw [List.flatMap_cons]
    rw [e, wordsBytes_eq ws, List.map_cons, wordsLe_cons]

theorem wordsLe_length : ∀ ws : List Word, (wordsLe ws).length = 8 * ws.length
  | [] => rfl
  | w :: ws => by
    rw [wordsLe_cons, List.length_append, leBytesN_length, wordsLe_length ws, List.length_cons]
    omega

/-- A word's eight bytes are read back as the word. -/
theorem bytesToWords_leB (x : Word) (rest : List UInt8) :
    bytesToWords (leBytesN 8 x ++ rest) = x :: bytesToWords rest := by
  have hl := leBytesN_length 8 x
  cases h : leBytesN 8 x ++ rest with
  | nil =>
    have h0 : (leBytesN 8 x ++ rest).length = 0 := congrArg List.length h
    rw [List.length_append, hl] at h0
    omega
  | cons b bs =>
    rw [bytesToWords_cons, ← h, List.take_left' hl, List.drop_left' hl, bytesNat_leBytesN]
    have e : BitVec.ofNat 64 (x.toNat % 2 ^ (8 * 8)) = x := by
      apply BitVec.eq_of_toNat_eq
      have lx := x.isLt
      rw [BitVec.toNat_ofNat, show (8 * 8 : Nat) = 64 from rfl]
      omega
    rw [e]

theorem bytesToWords_wordsLe : ∀ ws : List Word, bytesToWords (wordsLe ws) = ws
  | [] => bytesToWords_nil
  | w :: ws => by
    rw [wordsLe_cons, bytesToWords_leB, bytesToWords_wordsLe ws]

/-- The padding of a message of whole words that is `r` words into its last block. -/
def padTail (r : Nat) : List Word :=
  0x1F#64 :: (List.replicate (15 - r) 0#64 ++ [0x8000000000000000#64])

theorem padTail_bytes_2 :
    wordsLe (padTail 2) = [0x1F] ++ List.replicate (134 - 8 * 2) 0 ++ [0x80] := by decide +kernel

theorem padTail_bytes_6 :
    wordsLe (padTail 6) = [0x1F] ++ List.replicate (134 - 8 * 6) 0 ++ [0x80] := by decide +kernel

theorem padTail_bytes_7 :
    wordsLe (padTail 7) = [0x1F] ++ List.replicate (134 - 8 * 7) 0 ++ [0x80] := by decide +kernel

/-- **The padded message, as words.** -/
theorem pad_words (ws : List Nat) (r : Nat) (hr : ws.length % 17 = r)
    (ht : wordsLe (padTail r) = [0x1F] ++ List.replicate (134 - 8 * r) 0 ++ [0x80]) :
    bytesToWords (ts12Pad 0x1F (wordsBytes ws)) = ws.map (BitVec.ofNat 64) ++ padTail r := by
  have hlen : (wordsBytes ws).length = 8 * ws.length := by
    rw [wordsBytes_eq, wordsLe_length, List.length_map]
  have hpad : ts12Pad 0x1F (wordsBytes ws) =
      wordsBytes ws ++ ([0x1F] ++ List.replicate (134 - 8 * r) 0 ++ [0x80]) := by
    show (if (wordsBytes ws).length % 136 = 135 then wordsBytes ws ++ [(0x1F : UInt8) ||| 0x80]
      else wordsBytes ws ++ [0x1F] ++ List.replicate (134 - (wordsBytes ws).length % 136) 0 ++
        [0x80]) = _
    rw [hlen, ite_eq_right (by omega), show 8 * ws.length % 136 = 8 * r by omega]
    simp only [List.append_assoc]
  rw [hpad, ← ht, wordsBytes_eq, ← wordsLe_append, bytesToWords_wordsLe]

/-- **The state after a message of whole words** is the absorption of its words and the padding's. -/
theorem ts12State_words (P : Permutation) (ws : List Nat) (r : Nat) (hr : ws.length % 17 = r)
    (ht : wordsLe (padTail r) = [0x1F] ++ List.replicate (134 - 8 * r) 0 ++ [0x80]) :
    ts12State P 0x1F (wordsBytes ws) =
      ts12AbsorbLoop P (List.replicate 25 0#64) (ws.map (BitVec.ofNat 64) ++ padTail r) := by
  unfold ts12State
  rw [pad_words ws r hr ht]

theorem zip_xor_zero : ∀ (l : List Word) (n : Nat), l.length ≤ n →
    List.zipWith (· ^^^ ·) l (List.replicate n 0#64) = l
  | [], _, _ => rfl
  | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | x :: l, n + 1, h => by
    show (x ^^^ 0#64) :: List.zipWith (· ^^^ ·) l (List.replicate n 0#64) = x :: l
    rw [BitVec.xor_zero, zip_xor_zero l n (Nat.le_of_succ_le_succ h)]

/-- One block absorbed into the empty state is one permutation of the block and eight zeros. -/
theorem absorb_one_block (P : Permutation) (blk : List Word) (h : blk.length = 17) :
    ts12AbsorbLoop P (List.replicate 25 0#64) blk = P (blk ++ List.replicate 8 0#64) := by
  cases blk with
  | nil => exact absurd h (by decide)
  | cons w ws =>
    have e1 : (List.replicate 25 (0#64 : Word)).take 17 = List.replicate 17 0#64 := rfl
    have e2 : (List.replicate 25 (0#64 : Word)).drop 17 = List.replicate 8 0#64 := rfl
    rw [ts12AbsorbLoop_cons, List.take_of_length_le (Nat.le_of_eq h),
      List.drop_of_length_le (Nat.le_of_eq h), ts12AbsorbLoop_nil, e1, e2,
      zip_xor_zero _ 17 (Nat.le_of_eq h)]

/-- **A message of one block.** With `r` words of message, `r` at most 15: one permutation of the
words, the padding and eight words of zero. -/
theorem ts12State_one_block (P : Permutation) (ws : List Nat) (r : Nat) (hr : ws.length = r)
    (hr15 : r ≤ 15)
    (ht : wordsLe (padTail r) = [0x1F] ++ List.replicate (134 - 8 * r) 0 ++ [0x80]) :
    ts12State P 0x1F (wordsBytes ws) =
      P (ws.map (BitVec.ofNat 64) ++ padTail r ++ List.replicate 8 0#64) := by
  have hlen : (ws.map (BitVec.ofNat 64) ++ padTail r).length = 17 := by
    have e : (padTail r).length = (15 - r) + 2 := by
      unfold padTail
      rw [List.length_cons, List.length_append, List.length_replicate] <;> rfl
    rw [List.length_append, List.length_map, hr, e]
    omega
  rw [ts12State_words P ws r (by omega) ht, absorb_one_block P _ hlen]

/-! ## The premises, inhabited; and what the statements refuse -/

/-- The key's message has 2,824 words, 2 into its last block; the challenge's 2,828, 6 into it; a
stream's seed is 7 words. The premises of `pad_words` hold of those counts. -/
theorem pad_counts : 2824 % 17 = 2 ∧ 2828 % 17 = 6 ∧ 7 % 17 = 7 ∧
    (padTail 2).length = 15 ∧ (padTail 6).length = 11 ∧ (padTail 7).length = 10 := by decide

/-- The padding is not the 24-round sponge's: a first byte of `0x06` is not this tail. -/
#tooth tooth_pad_domain : wordsLe (padTail 7) ≠ [0x06] ++ List.replicate (134 - 8 * 7) 0 ++ [0x80] := by
  decide +kernel

end PanZk.Zkvm.QuorumCert

#assert_std_axioms PanZk.Zkvm.QuorumCert.pad_words PanZk.Zkvm.QuorumCert.ts12State_words
  PanZk.Zkvm.QuorumCert.absorb_one_block PanZk.Zkvm.QuorumCert.ts12State_one_block
  PanZk.Zkvm.QuorumCert.padTail_bytes_2 PanZk.Zkvm.QuorumCert.padTail_bytes_6
  PanZk.Zkvm.QuorumCert.padTail_bytes_7 PanZk.Zkvm.QuorumCert.pad_counts
  PanZk.Zkvm.QuorumCert.tooth_pad_domain
