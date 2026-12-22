-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldTraceDraws

/-! Decode every limb from the independent 49-byte little-endian input, including the unaligned second window. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000


theorem slice_byte (cd : Bytes) (p n i : Nat) (hi : i < n) :
    (little (cd.sliceD p n 0) >>> (8*i)) % 256 = (cd.getD (p+i) 0).toNat := by
  rw [lowByte _ _ (by rw [Sym.length_sliceD]; exact hi)]
  simp only [Sym.sliceD_eq_map,List.getElem_map,List.getElem_range]

theorem rev_byte_cd (cd : Bytes) (p i : Nat) (hi : i < 32) :
    (cdw cd p >>> (248-8*i))%256 = (cd.getD (p+i) 0).toNat := by
  have h := congrArg UInt8.toNat (word_byte _ i (cdw_lt cd p) hi)
  simp only [UInt8.toNat_ofNat',read_word,Sym.sliceD_eq_map,List.getElem_map,List.getElem_range] at h
  exact h

theorem read_bit (cd : Bytes) (p offset j : Nat) (hj : j < 256)
    (hl : offset*8+j < 392) :
    (bswap256 (cdw cd (p+offset))).testBit j =
    (little (cd.sliceD p 49 0)).testBit (offset*8+j) := by
  have h := rev_byte_cd cd (p+offset) (j/8) (by omega)
  rw [Nat.add_assoc p,← slice_byte cd p 49 _ (by omega)] at h
  have he := congrArg (fun x : Nat => x.testBit (j%8)) h
  simp only [show 256 = 2^8 by decide,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,
    decide_eq_true (show j%8 < 8 by omega),Bool.true_and] at he
  rw [bswap256_bit _ _ hj,
    show (31-j/8)*8+j%8 = 248-8*(j/8)+j%8 by omega,he]
  congr 1; omega

theorem limb_eq (cd : Bytes) (p j i : Nat) (hj : j < 2) (hi : i < 4) :
    limb49 (window cd p j) j i = get (readK cd p) (4*j+i) := by
  rw [readK,tab_get _ _ _ (by omega),limb49,window,show pkfQ49Mask = 2^49-1 by decide,
    Nat.and_two_pow_sub_one_eq_mod]
  apply Nat.eq_of_testBit_eq
  intro l
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_shiftRight]
  by_cases h : l < 49
  · rw [read_bit _ _ _ _ (by omega) (by omega),
      show 24*j*8+(4*j+49*i+l) = 49*(4*j+i)+l by omega]
  · simp [h]

theorem window_packed (cd : Bytes) (p j : Nat) (hj : j < 2) :
    lanes (window cd p j) j = half (readK cd p) (4*j) := by
  rw [lanes,limb_eq _ _ _ _ hj (by decide),limb_eq _ _ _ _ hj (by decide),
    limb_eq _ _ _ _ hj (by decide),limb_eq _ _ _ _ hj (by decide)]
  rfl

theorem canonical_small {cd : Bytes} {p : Nat} (h : canonical8 cd p) : Small (readK cd p) := by
  have sizes : (readK cd p).size = 8 := by simp [readK, tab]
  intro i
  by_cases low : i < 8
  · obtain ⟨x,y⟩ := h
    unfold canonical4 at x y
    have e : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (limb_eq cd p 0 0 (by decide) (by decide)) ▸ x.1
    · exact (limb_eq cd p 0 1 (by decide) (by decide)) ▸ x.2.1
    · exact (limb_eq cd p 0 2 (by decide) (by decide)) ▸ x.2.2.1
    · exact (limb_eq cd p 0 3 (by decide) (by decide)) ▸ x.2.2.2
    · exact (limb_eq cd p 1 0 (by decide) (by decide)) ▸ y.1
    · exact (limb_eq cd p 1 1 (by decide) (by decide)) ▸ y.2.1
    · exact (limb_eq cd p 1 2 (by decide) (by decide)) ▸ y.2.2.1
    · exact (limb_eq cd p 1 3 (by decide) (by decide)) ▸ y.2.2.2
  · rw [empty_slot (by omega)]
    decide

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.window_packed
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.canonical_small
