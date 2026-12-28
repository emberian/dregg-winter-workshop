-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SolanaSquaredSbpfGeneralRuntime
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInputWalk
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceRows

/-! # From the emitted legacy words to the entry relation

An ABI layout proof supplies bytes only for actual input words. The
dictionary range theorem excludes a spurious high address. Stack and
heap words start at zero and the final input word may be short.
-/

namespace SolanaLift.SolanaSquared.SbpfGeneral

open Svm PanZk.Zkvm PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SbpfChipletSound (Touched HasWord wordLen)
open PanZk.Zkvm.SolanaSquared.Book (Word)
open PanZk.Zkvm.SolanaSquared.SbpfEvidence

set_option autoImplicit false

/-- The bytes in a single word, with an exclusive bound at the end of
the actual input. Padding beyond that bound is intentionally absent. -/
def Encodes (buf : ByteArray) (pos : Nat) (w : Word) : Prop :=
  ∀ k < 8, 8 * pos + k < buf.size →
    (buf.get! (8 * pos + k)).toBitVec = (w >>> (8 * k)).setWidth 8

theorem before_word {len : Word} {buf : ByteArray} {w : Touched}
    (size : buf.size = len.toNat) (small : len.toNat < 2 ^ 32)
    (align : w.addr.toNat % 8 = 0)
    (range : 0x400000000 ≤ w.addr.toNat → w.addr.toNat < 0x400000000 + len.toNat)
    (bytes : if isInputWord w then Encodes buf (wordPosition w).toNat w.before else w.before = 0#64) :
    HasWord len (initial buf) w.addr w.before := by
  intro k hk
  unfold wordLen at hk
  change k < (if 0x400000000 ≤ w.addr.toNat ∧ 0x400000000 + len.toNat < w.addr.toNat + 8
    then 0x400000000 + len.toNat - w.addr.toNat else 8) at hk
  have lt : k < 8 := by split at hk <;> omega
  have addr : (w.addr + BitVec.ofNat 64 k).toNat = w.addr.toNat + k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  unfold initial
  rw [addr, show SbpfWordSem.inputBase.toNat = 0x400000000 from rfl]
  split at bytes
  · rename_i inp
    have p := position_address inp align
    rw [if_neg (by omega), show w.addr.toNat + k - 0x400000000 =
      8 * (wordPosition w).toNat + k by omega]
    apply bytes k lt
    split at hk <;> omega
  · rename_i other
    have below : w.addr.toNat < 0x400000000 := by
      apply Nat.lt_of_not_ge
      intro ge
      apply other
      rw [isInputWord, decide_eq_true_eq]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
      omega
    rw [if_pos (by omega), bytes]
    simp

theorem before_column {mem : Heap} {len dict : Word} {n : Nat} {buf : ByteArray}
    {layout : Nat → Word → Prop}
    (size : buf.size = len.toNat) (small : len.toNat < 2 ^ 32)
    (range : RowRange len (dictRowsFrom mem dict 0 n))
    (abi : ∀ pos w, layout pos w → Encodes buf pos w)
    (visits : ∀ w ∈ dictRowsFrom mem dict 0 n,
      if isInputWord w then layout (wordPosition w).toNat w.before else w.before = 0#64) :
    ∀ w ∈ dictRowsFrom mem dict 0 n, HasWord len (initial buf) w.addr w.before := by
  intro w hw
  apply before_word size small (dictRows_aligned mem dict 0 n w hw) (range w hw)
  have h := visits w hw
  split <;> rename_i inp
  · rw [if_pos inp] at h
    exact abi _ _ h
  · rw [if_neg inp] at h
    exact h

#assert_std_axioms before_word before_column

end SolanaLift.SolanaSquared.SbpfGeneral
