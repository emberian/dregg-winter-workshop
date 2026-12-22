-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldSampleBytes

/-! Little-endian counters and little-endian u64 reads of a 32-byte squeeze block. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000


def topCounter (x : Nat) := (bsw x <<< 192) % 2^256

private theorem rev_bit (x j : Nat) (hj : j < 64) :
    (bsw x).testBit j = x.testBit (8*(7-j/8)+j%8) := by
  rw [bsw_eq]
  unfold bswap64
  simp only [Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,Nat.testBit_mod_two_pow]
  iterate 64
    rcases j with _|j
    · simp +decide
  omega

theorem rev_byte (x j : Nat) (hj : j < 8) :
    (bsw x >>> (56-8*j))%2^8 = (x >>> (8*j))%2^8 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_shiftRight]
  by_cases h : i < 8
  · rw [rev_bit _ _ (by omega),show 8*(7-(56-8*j+i)/8)+(56-8*j+i)%8 = 8*j+i by omega]
  · simp [h]

theorem counter_bytes (x : Nat) : (word (topCounter x)).take 8 = leBytes 8 x := by
  apply List.ext_getElem
  · simp [leBytes,word_length]
  · intro i hi hj
    have h : i < 8 := by simpa [leBytes] using hj
    rw [List.getElem_take, ← word_byte _ _ (show topCounter x < 2^256 from Nat.mod_lt _ (by decide))
      (show i < 32 by omega)]
    simp only [leBytes,List.getElem_map,List.getElem_range]
    apply UInt8.toNat.inj
    rw [UInt8.toNat_ofNat',UInt8.toNat_ofNat',← rev_byte _ _ h]
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [topCounter,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_shiftLeft]
    by_cases hj8 : j < 8
    · simp only [decide_eq_true hj8,decide_eq_true (show 248-8*i+j < 256 by omega),
        decide_eq_true (show 248-8*i+j ≥ 192 by omega),Bool.true_and,
        show 248-8*i+j-192 = 56-8*i+j by omega]
    · simp [hj8]

def chunk (x i : Nat) := (x >>> (192-64*i)) &&& pkfMask64

theorem chunk_lt (x i : Nat) : chunk x i < 2^256 :=
  Nat.lt_of_le_of_lt Nat.and_le_right (by decide : pkfMask64 < 2^256)

private theorem chunk_byte (x i j : Nat) (hi : i < 4) (hj : j < 8) :
    (bsw (chunk x i) >>> (8*j))%2^8 = octet x (8*i+j) := by
  have h := rev_byte (chunk x i) (7-j) (by omega)
  rw [show 56-8*(7-j) = 8*j by omega] at h
  rw [h, chunk, show pkfMask64 = 2^64-1 by decide, Nat.and_two_pow_sub_one_eq_mod,octet,and_ff,
    show 256 = 2^8 by decide]
  apply Nat.eq_of_testBit_eq
  intro m
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  by_cases hm : m < 8
  · rw [decide_eq_true (show 8*(7-j)+m < 64 by omega),Bool.true_and,
      show 192-64*i+(8*(7-j)+m) = 248-8*(8*i+j)+m by omega]
  · simp [hm]

theorem chunk_read (msg : Bytes) (i : Nat) (hi : i < 4) :
    bsw (chunk (digest msg) i) = (hashLE msg >>> (64*i)) % 2^64 := by
  apply Nat.eq_of_testBit_eq
  intro n
  by_cases hn : n < 64
  · have e := chunk_byte (digest msg) i (n/8) hi (by omega)
    rw [octet_hash _ _ (by omega),show (256:Nat) = 2^8 by decide] at e
    have h := congrArg (fun x : Nat => x.testBit (n%8)) e
    simp only [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,
      decide_eq_true (show n%8 < 8 by omega),Bool.true_and,
      show 8*(n/8)+n%8 = n by omega,show 8*(8*i+n/8)+n%8 = 64*i+n by omega] at h
    rw [Nat.testBit_mod_two_pow,decide_eq_true hn,Bool.true_and,Nat.testBit_shiftRight,h]
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (bsw_lt _)
          (Nat.pow_le_pow_right (by decide) (by omega))),Nat.testBit_mod_two_pow]
    simp [hn]

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.counter_bytes
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.chunk_read
