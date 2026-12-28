-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.KernelBountyLeg
import PanZk.Zkvm.MlDsaBook.ShakeBridge
import PanZk.WitnessedCall.ValueCommitGadgets

/-!
# The sponge of the kernel bounty books is `TurboSHAKE256`

Regions 1 and 2 of the books of `KernelBountyLeg`. The message of a call of region 2 is the `n` bytes
from the word address `p` on (`msgBytes`). `sponge12_region`: an accepted call returns a list whose
first four words are the first four lanes of the sponge over that message. `hashFrame_bwp`: for the
entries, those are the first 32 bytes of `Dsig.Emit.turboShake256List` of the message under the
domain byte `0x1f` (`frameDigest`), which is how `digest50` begins.
-/

namespace PanZk.Zkvm.KernelBountyLeg

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.MosaicLeg (Wire packOutsGo)
open PanZk.Zkvm.ProofFission.Book (Below)
open PanZk.Zkvm.MlDsaBook (vs wd IsPerm wordByte wordByte_testBit carried cellsW fromW xorL permW loopW vs_length vs_carried
  bwp_permW bwp_cellsW bwp_fromW bwp_xorL bwp_loopW Below.mono' below_carried uint8_eq_of_testBit)
open PanZk.WitnessedCall.Text (lanesOf perm_lane absorbFin turboShake_eq squeeze_eq keccakP12_eq rounds_eq)
open PanZk.Zkvm.SemVmTranscript (placed xorBytesFrom lane_xorBytesFrom getLane_xorLane)
open Dsig.Emit (KeccakState getLaneKs xorByteKs xorLaneKs turboShake256List squeezeByteList)

set_option autoImplicit false

/-! ## Bytes of words -/

/-- Byte `i` of a sequence of words, the low byte of a word first. -/
def byteOf (f : Nat → Word) (i : Nat) : UInt8 := wordByte (f (i / 8)) (i % 8)

/-- The first `n` bytes of a sequence of words. -/
def bytesOf (f : Nat → Word) (n : Nat) : List UInt8 := (List.range n).map (byteOf f)

theorem bytesOf_length (f : Nat → Word) (n : Nat) : (bytesOf f n).length = n := by simp [bytesOf]

theorem bytesOf_getD (f : Nat → Word) {n i : Nat} (h : i < n) : (bytesOf f n).getD i 0 = byteOf f i := by
  simp [bytesOf, List.getD_eq_getElem?_getD, h]

theorem bytesOf_congr {f g : Nat → Word} {n : Nat} (h : ∀ i, i < n → f (i / 8) = g (i / 8)) : bytesOf f n = bytesOf g n :=
  List.map_congr_left fun i hi => by unfold byteOf; rw [h i (List.mem_range.1 hi)]

theorem bytesOf_add (f : Nat → Word) (m n : Nat) : bytesOf f (m + n) = bytesOf f m ++ (List.range n).map fun i => byteOf f (m + i) := by
  unfold bytesOf
  rw [List.range_add, List.map_append, List.map_map]
  rfl

theorem bytesOf_take (f : Nat → Word) {m n : Nat} (h : m ≤ n) : (bytesOf f n).take m = bytesOf f m := by
  obtain ⟨k, rfl⟩ := Nat.le.dest h
  rw [bytesOf_add, List.take_left' (bytesOf_length f m)]

theorem bytesOf_drop (f : Nat → Word) {n : Nat} (h : 136 ≤ n) : (bytesOf f n).drop 136 = bytesOf (fun i => f (17 + i)) (n - 136) := by
  obtain ⟨k, rfl⟩ := Nat.le.dest h
  rw [bytesOf_add, List.drop_left' (bytesOf_length f 136), Nat.add_sub_cancel_left]
  refine List.map_congr_left fun i _ => ?_
  unfold byteOf
  rw [show (136 + i) / 8 = 17 + i / 8 by omega, show (136 + i) % 8 = i % 8 by omega]

/-- A bit of the lane `j` of bytes laid down from byte `p` on. -/
theorem placed_bit : ∀ (bs : List UInt8) (p j b : Nat), b < 64 →
    (placed bs p j).toBitVec.getLsbD b =
      (decide (p ≤ 8 * j + b / 8) && (bs.getD (8 * j + b / 8 - p) 0).toNat.testBit (b % 8))
  | [], p, j, b, _ => by simp [placed]
  | x :: xs, p, j, b, hb => by
    have shl : ∀ r, r < 8 → ((x.toUInt64 <<< (r * 8).toUInt64).toBitVec).getLsbD b = (decide (b / 8 = r) && x.toNat.testBit (b % 8)) := by
      intro r hr
      have e : ((r * 8).toUInt64.toBitVec % (64 : BitVec 64)).toNat = r * 8 := by
        have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      rw [UInt64.toBitVec_shiftLeft, BitVec.shiftLeft_eq', e, BitVec.getLsbD_shiftLeft, decide_eq_true hb, Bool.true_and]
      have lt : ∀ k, x.toUInt64.toBitVec.getLsbD k = x.toNat.testBit k := by
        intro k
        rw [← BitVec.testBit_toNat]
        exact congrArg (Nat.testBit · k) (UInt8.toNat_toUInt64 x)
      rw [lt]
      by_cases h : b / 8 = r
      · rw [decide_eq_true h, Bool.true_and, decide_eq_false (by omega), Bool.not_false, Bool.true_and]
        congr 1; omega
      · rw [decide_eq_false h, Bool.false_and]
        by_cases l : b < r * 8
        · rw [decide_eq_true l]; rfl
        · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.toNat_lt (Nat.pow_le_pow_right (by decide) (show 8 ≤ b - r * 8 by omega))), Bool.and_false]
    rw [placed, UInt64.toBitVec_xor, BitVec.getLsbD_xor, placed_bit xs (p + 1) j b hb]
    by_cases h : p / 8 = j
    · rw [ite_eq_left h, shl _ (Nat.mod_lt _ (by decide))]
      by_cases at_ : 8 * j + b / 8 = p
      · rw [decide_eq_true (show b / 8 = p % 8 by omega), decide_eq_false (show ¬ p + 1 ≤ 8 * j + b / 8 by omega),
          decide_eq_true (show p ≤ 8 * j + b / 8 by omega), show 8 * j + b / 8 - p = 0 by omega]
        simp
      · rw [decide_eq_false (show ¬ b / 8 = p % 8 by omega), Bool.false_and, Bool.false_xor]
        by_cases l : p + 1 ≤ 8 * j + b / 8
        · rw [decide_eq_true l, decide_eq_true (show p ≤ 8 * j + b / 8 by omega), show 8 * j + b / 8 - p = (8 * j + b / 8 - (p + 1)) + 1 by omega]
          simp
        · rw [decide_eq_false l, decide_eq_false (show ¬ p ≤ 8 * j + b / 8 by omega)]; rfl
    · rw [ite_eq_right h, show (0 : UInt64).toBitVec.getLsbD b = false by simp, Bool.false_xor]
      by_cases l : p + 1 ≤ 8 * j + b / 8
      · rw [decide_eq_true l, decide_eq_true (show p ≤ 8 * j + b / 8 by omega), show 8 * j + b / 8 - p = (8 * j + b / 8 - (p + 1)) + 1 by omega]
        simp
      · rw [decide_eq_false l, decide_eq_false (show ¬ p ≤ 8 * j + b / 8 by omega)]; rfl

/-- A bit of the lane `j` of the first `n` bytes of the words `f`. -/
theorem placed_bytesOf (f : Nat → Word) (n j b : Nat) (hb : b < 64) :
    (placed (bytesOf f n) 0 j).toBitVec.getLsbD b = (decide (8 * j + b / 8 < n) && (f j).getLsbD b) := by
  rw [placed_bit _ _ _ _ hb, decide_eq_true (Nat.zero_le _), Bool.true_and, Nat.sub_zero]
  by_cases h : 8 * j + b / 8 < n
  · rw [bytesOf_getD f h, decide_eq_true h, Bool.true_and, byteOf, wordByte_testBit, decide_eq_true (Nat.mod_lt _ (by decide)), Bool.true_and,
      show (8 * j + b / 8) / 8 = j by omega, show 8 * ((8 * j + b / 8) % 8) + b % 8 = b by omega]
  · rw [decide_eq_false h, Bool.false_and, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [bytesOf_length]; omega)]
    simp

/-! ## A block of the sponge -/

/-- A full block. -/
theorem lanes_full (f : Nat → Word) (st : KeccakState) (j : Nat) (hj : j < 25) :
    lanesOf (xorBytesFrom (bytesOf f 136) st 0) j = lanesOf st j ^^^ if j < 17 then f j else 0#64 := by
  unfold lanesOf
  rw [lane_xorBytesFrom _ _ _ (by rw [bytesOf_length]; decide) j hj, UInt64.toBitVec_xor]
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  rw [placed_bytesOf f 136 j b hb]
  by_cases h : j < 17
  · rw [ite_eq_left h, decide_eq_true (by omega), Bool.true_and]
  · rw [ite_eq_right h, decide_eq_false (by omega), Bool.false_and, BitVec.getLsbD_zero]

/-- The low `8 r` bits. -/
def lowMask (r : Nat) : Word := (1#64 <<< (8 * r)) - 1#64
/-- The domain byte `0x1f` at byte `r`. -/
def domAt (r : Nat) : Word := (1#64 <<< (8 * r)) <<< 5 - 1#64 <<< (8 * r)

theorem lowMask_bit : ∀ r, r < 8 → ∀ b, b < 64 → (lowMask r).getLsbD b = decide (b < 8 * r) := by decide +kernel
theorem domAt_bit : ∀ r, r < 8 → ∀ b, b < 64 → (domAt r).getLsbD b = (decide (8 * r ≤ b) && decide (b < 8 * r + 5)) := by decide +kernel
theorem dom_eq : ∀ r, r < 8 → ((0x1f : UInt8).toUInt64 <<< (r * 8).toUInt64).toBitVec = domAt r := by decide +kernel
theorem end_eq : ((0x80 : UInt8).toUInt64 <<< ((135 % 8) * 8).toUInt64).toBitVec = w64 (2 ^ 63) := by decide +kernel
theorem end_bit : ∀ b, b < 64 → (w64 (2 ^ 63)).getLsbD b = decide (b = 63) := by decide +kernel

/-- What the program puts in place of the word `k` of a block that starts with `n` bytes left. -/
def padded (n k : Nat) (x : Word) : Word :=
  let v := if k = n / 8 then domAt (n % 8) ||| (lowMask (n % 8) &&& x) else if k < n / 8 then x else 0#64
  if k = 16 then (if 136 ≤ n then v else v ||| w64 (2 ^ 63)) else v

theorem padded_full {n k : Nat} (h : 136 ≤ n) (hk : k < 17) (x : Word) : padded n k x = x := by
  unfold padded
  dsimp only
  rw [ite_eq_right (show ¬ k = n / 8 by omega), ite_eq_left (show k < n / 8 by omega), ite_eq_left h]
  split <;> rfl

/-- The last block. -/
theorem lanes_last (f : Nat → Word) (st : KeccakState) {n : Nat} (hn : n < 136) (j : Nat) (hj : j < 25) :
    lanesOf (xorByteKs (xorByteKs (xorBytesFrom (bytesOf f n) st 0) (bytesOf f n).length 0x1f) 135 0x80) j =
      lanesOf st j ^^^ if j < 17 then padded n j (f j) else 0#64 := by
  have hr : n % 8 < 8 := Nat.mod_lt _ (by decide)
  rw [bytesOf_length]
  unfold lanesOf xorByteKs
  rw [getLane_xorLane _ _ _ _ (by decide) hj, getLane_xorLane _ _ _ _ (by omega) hj,
    lane_xorBytesFrom _ _ _ (by rw [bytesOf_length]; omega) j hj]
  have key : ∀ (d e : Prop) [Decidable d] [Decidable e] (s p : UInt64) (u v : UInt64),
      (if d then (if e then s ^^^ p ^^^ u else s ^^^ p) ^^^ v else (if e then s ^^^ p ^^^ u else s ^^^ p)).toBitVec =
        s.toBitVec ^^^ (p.toBitVec ^^^ (if e then u.toBitVec else 0#64) ^^^ (if d then v.toBitVec else 0#64)) := by
    intro d e _ _ s p u v
    by_cases d <;> by_cases e <;> simp_all [BitVec.xor_assoc]
  rw [key, dom_eq _ hr, end_eq]
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor, placed_bytesOf f n j b hb]
  have h16 : (135 / 8 = j) ↔ j = 16 := by omega
  have hdom : (if n / 8 = j then domAt (n % 8) else 0#64).getLsbD b = (decide (n / 8 = j) && (decide (8 * (n % 8) ≤ b) && decide (b < 8 * (n % 8) + 5))) := by
    split
    · next h => rw [domAt_bit _ hr b hb, decide_eq_true h, Bool.true_and]
    · next h => rw [decide_eq_false h, Bool.false_and, BitVec.getLsbD_zero]
  have hend : (if 135 / 8 = j then w64 (2 ^ 63) else 0#64).getLsbD b = (decide (j = 16) && decide (b = 63)) := by
    split
    · next h => rw [end_bit b hb, decide_eq_true (h16.1 h), Bool.true_and]
    · next h => rw [decide_eq_false (fun x => h (h16.2 x)), Bool.false_and, BitVec.getLsbD_zero]
  rw [hdom, hend]
  by_cases h17 : j < 17
  · rw [ite_eq_left h17]
    have hv : (if j = n / 8 then domAt (n % 8) ||| (lowMask (n % 8) &&& f j) else if j < n / 8 then f j else 0#64).getLsbD b =
        ((decide (8 * j + b / 8 < n) && (f j).getLsbD b) ^^ (decide (n / 8 = j) && (decide (8 * (n % 8) ≤ b) && decide (b < 8 * (n % 8) + 5)))) := by
      by_cases a : j = n / 8
      · rw [ite_eq_left a, BitVec.getLsbD_or, BitVec.getLsbD_and, domAt_bit _ hr b hb, lowMask_bit _ hr b hb, decide_eq_true (show n / 8 = j from a.symm), Bool.true_and]
        by_cases l : b < 8 * (n % 8)
        · rw [decide_eq_true l, decide_eq_false (show ¬ 8 * (n % 8) ≤ b by omega), decide_eq_true (show 8 * j + b / 8 < n by omega)]
          simp
        · rw [decide_eq_false l, decide_eq_false (show ¬ 8 * j + b / 8 < n by omega)]
          simp
      · rw [ite_eq_right a, decide_eq_false (show ¬ n / 8 = j from fun x => a x.symm), Bool.false_and, Bool.xor_false]
        by_cases l : j < n / 8
        · rw [ite_eq_left l, decide_eq_true (show 8 * j + b / 8 < n by omega), Bool.true_and]
        · rw [ite_eq_right l, decide_eq_false (show ¬ 8 * j + b / 8 < n by omega), Bool.false_and, BitVec.getLsbD_zero]
    unfold padded
    dsimp only
    by_cases a : j = 16
    · rw [ite_eq_left a, ite_eq_right (show ¬ 136 ≤ n by omega), BitVec.getLsbD_or, hv, end_bit b hb, decide_eq_true a, Bool.true_and]
      by_cases t : b = 63
      · have h1 : ¬ 8 * j + b / 8 < n := by omega
        have h2 : ¬ (n / 8 = j ∧ b < 8 * (n % 8) + 5) := by omega
        rw [decide_eq_true t, decide_eq_false h1]
        by_cases x : n / 8 = j
        · rw [decide_eq_false (show ¬ b < 8 * (n % 8) + 5 from fun y => h2 ⟨x, y⟩)]; simp
        · rw [decide_eq_false x]; simp
      · rw [decide_eq_false t, Bool.or_false, Bool.xor_false]
    · rw [ite_eq_right a, hv, decide_eq_false a, Bool.false_and, Bool.xor_false]
  · rw [ite_eq_right h17, decide_eq_false (show ¬ 8 * j + b / 8 < n by omega), decide_eq_false (show ¬ n / 8 = j by omega),
      decide_eq_false (show ¬ j = 16 by omega)]
    simp

/-- `keccakP12` of the circuits is `keccakP12` of the reference. -/
theorem perm_is (S : Nat → Word) (st : KeccakState) (h : ∀ j, j < 25 → S j = lanesOf st j) :
    ∀ i, i < 25 → Dsig.Compiler.SlabKeccak.keccakP12 S i = lanesOf (Dsig.Emit.keccakP12 st) i := by
  have e : Dsig.Compiler.SlabKeccak.keccakP12 S = keccakPRounds 12 12 S := by
    rw [rounds_eq]
    unfold Dsig.Compiler.SlabKeccak.keccakP12 Dsig.Compiler.SlabKeccak.keccakRounds
    simp only [List.range_succ, List.range_zero, List.nil_append, List.foldl_append, List.foldl_cons, List.foldl_nil, PanZk.WitnessedCall.Text.rc12]
    rfl
  rw [e]
  exact perm_lane S st h

/-- The first four lanes, as a digest. -/
def headOf (st : KeccakState) : Dg := ⟨lanesOf st 0, lanesOf st 1, lanesOf st 2, lanesOf st 3⟩

/-- The digest of a message: the first 32 bytes of `TurboSHAKE256` with the domain byte `0x1f`, as four words. `digest50` of an
engine's frame begins with them. -/
def frameDigest (msg : List UInt8) : Dg := headOf (absorbFin 0x1f (msg.length / 136) {} msg)

theorem headOf_bytes (st : KeccakState) (n : Nat) (hn : 32 ≤ n) (h136 : n ≤ 136) :
    (squeezeByteList n 0 st).take 32 = bytesOf (fun i => lanesOf st i) 32 := by
  rw [squeeze_eq st n 0 (by omega), ← List.map_take, List.take_range, Nat.min_eq_left hn]
  unfold bytesOf
  refine List.map_congr_left fun t ht => ?_
  have ht := List.mem_range.1 ht
  rw [Nat.zero_add]
  apply uint8_eq_of_testBit
  intro k hk
  rw [byteOf, wordByte_testBit, decide_eq_true hk, Bool.true_and, UInt64.toNat_toUInt8, Nat.testBit_mod_two_pow, decide_eq_true hk, Bool.true_and,
    UInt64.toNat_shiftRight, Nat.testBit_shiftRight]
  have : ((t % 8) * 8).toUInt64.toNat % 64 = 8 * (t % 8) := by
    have : t % 8 = 0 ∨ t % 8 = 1 ∨ t % 8 = 2 ∨ t % 8 = 3 ∨ t % 8 = 4 ∨ t % 8 = 5 ∨ t % 8 = 6 ∨ t % 8 = 7 := by omega
    rcases this with h | h | h | h | h | h | h | h <;> rw [h] <;> rfl
  rw [this, ← BitVec.testBit_toNat]
  rfl

/-- **`frameDigest` is the beginning of `TurboSHAKE256`.** -/
theorem frameDigest_bytes (msg : List UInt8) :
    (turboShake256List msg 0x1f 50).take 32 = bytesOf (fun i => (frameDigest msg).words.getD i 0#64) 32 := by
  rw [turboShake_eq, headOf_bytes _ 50 (by decide) (by decide)]
  refine bytesOf_congr fun i hi => ?_
  have : i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 2 ∨ i / 8 = 3 := by omega
  rcases this with h | h | h | h <;> rw [h] <;> rfl

end PanZk.Zkvm.KernelBountyLeg
