-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldSampleMem

/-! Endian and counter arithmetic shared by the two Keccak streams. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000


open Dreggference.Evm.P3OrdinaryRun (rd_split toNat_append)

def digest (msg : Bytes) := (Bytes.keccak msg).toNat
def octet (x j : Nat) := (x >>> (248-8*j)) &&& 255

theorem digest_lt (m : Bytes) : digest m < 2^256 := U256.toNat_lt _

private theorem extract (p q : Bytes) (b : UInt8) :
    (Bytes.toNat (p ++ [b] ++ q) / 256^q.length) % 256 = b.toNat := by
  rw [toNat_append,Nat.mul_comm _ (256^q.length),Nat.mul_add_div (Nat.pow_pos (by decide)),
    Nat.div_eq_of_lt (Bytes.toNat_lt _), Nat.add_zero, toNat_append,List.length_singleton,Nat.pow_one]
  have e : Bytes.toNat [b] = b.toNat := by rw [toNat_cons',List.length_nil,Nat.pow_zero,Nat.mul_one]; rfl
  rw [e,Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (UInt8.toNat_lt b)]

theorem lowByte (bs : Bytes) (j : Nat) (hj : j < bs.length) :
    (little bs >>> (8*j)) % 256 = bs[j].toNat := by
  have eq := extract (bs.drop (j+1)).reverse (bs.take j).reverse bs[j]
  have rev : bs.reverse = (bs.drop (j+1)).reverse ++ [bs[j]] ++ (bs.take j).reverse := by
    have h := congrArg List.reverse (List.take_append_drop (j+1) bs)
    rw [List.take_succ_eq_append_getElem hj] at h
    simp only [List.reverse_append,List.reverse_singleton,List.append_assoc] at h
    rw [List.append_assoc]
    exact h.symm
  rw [← rev,List.length_reverse,List.length_take,Nat.min_eq_left (by omega),
      show (256:Nat) = 2^8 by decide, ← Nat.pow_mul] at eq
  rw [little,Nat.shiftRight_eq_div_pow]
  exact eq

theorem octet_hash (msg : Bytes) (j : Nat) (hj : j < 32) :
    octet (digest msg) j = (hashLE msg >>> (8*j)) % 256 := by
  have word_eq : word (digest msg) = keccak256Bytes msg := by
    unfold word keccak256Bytes
    have e : Nat.toU256 (digest msg) = Bytes.keccak msg := by
      apply U256.toNat_inj
      rw [U256.toNat_toU256_of_lt (digest_lt _)]
      rfl
    rw [e]
  have h := congrArg UInt8.toNat (word_byte (digest msg) j (digest_lt _) hj)
  rw [UInt8.toNat_ofNat'] at h
  unfold hashLE
  rw [← word_eq, lowByte _ _ (by rw [word_length]; exact hj), octet, and_ff]
  exact h

def combine16 (x y : Nat) := x ||| ((y <<< 8) % 2^256)
theorem combine16_eq (x n : Nat) :
    combine16 ((x >>> n)%256) ((x >>> (n+8))%256) = (x >>> n) % 2^16 := by
  rw [Nat.shiftRight_add, combine16, Nat.mod_eq_of_lt
    (show (((x >>> n >>> 8)%256) <<< 8) < 2^256 by rw [Nat.shiftLeft_eq]; omega),
    Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt (show (x >>> n)%256 < 2^8 by omega),
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow (x >>> n)]
  omega

theorem candidate_eq (s t b o : Nat) (ho : o < 16) :
    combine16 (octet (digest (packet s t (b%2^256))) (2*o))
      (octet (digest (packet s t (b%2^256))) (2*o+1)) = c80Candidate s t (16*b+o) := by
  rw [packet_mod,octet_hash _ _ (by omega),octet_hash _ _ (by omega),
    show 8*(2*o+1) = 8*(2*o)+8 by omega,combine16_eq,show 8*(2*o) = 16*o by omega]
  unfold c80Candidate
  rw [show (16*b+o)/16 = b by omega,show (16*b+o)%16 = o by omega]
  rfl

def signBit (x k : Nat) := (octet x (k/8) >>> (k%8)) &&& 1

theorem sign_eq (m : Bytes) (k : Nat) (h : k < 80) :
    signBit (digest m) k = if (hashLE m).testBit k then 1 else 0 := by
  have eq : ∀ x : Nat, (x &&& 1) = if x.testBit 0 then 1 else 0 := by
    intro x
    rw [Nat.and_comm, Nat.one_and_eq_mod_two, Nat.testBit_zero]
    by_cases he : x%2 = 1
    · simp [he]
    · simp [show x%2 = 0 by omega]
  rw [signBit,eq,octet_hash _ _ (by omega),Nat.testBit_shiftRight, Nat.add_zero,
    show 256 = 2^8 by decide,Nat.testBit_mod_two_pow,decide_eq_true (show k%8 < 8 by omega),
    Bool.true_and,Nat.testBit_shiftRight,show 8*(k/8)+k%8 = k by omega]

theorem readByte (f : Mem) (a : Nat) : octet (val f a) 0 = (f a).toNat := by
  have h : rd f a 32 = [f a] ++ rd f (a+1) 31 := rd_split f a 1 31
  have e := extract [] (rd f (a+1) 31) (f a)
  rw [List.nil_append,← h,rd_length] at e
  rw [octet,val,and_ff,Nat.shiftRight_eq_div_pow]
  exact e

theorem cut_byte (x : Nat) : UInt8.ofNat (x &&& 255) = UInt8.ofNat x := by
  apply UInt8.toNat.inj
  rw [and_ff,UInt8.toNat_ofNat',UInt8.toNat_ofNat',show 2^8 = 256 by decide,Nat.mod_mod]

end Dreggference.Evm.PikkuFoldSeam.Reference.C80

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.C80.candidate_eq
  Dreggference.Evm.PikkuFoldSeam.Reference.C80.sign_eq
  Dreggference.Evm.PikkuFoldSeam.Reference.C80.readByte
