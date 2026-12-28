-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryWebAttestedChild.JsonAtPath
import PanZk.WitnessedCall.RecordChain

/-! # The agent key encoded by a segment header and its four following words -/

namespace PanZk.Zkvm.SolanaSquared.DirectoryWebChild

open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book (Word Dg)
open PanZk.WitnessedCall (Bytes)
open PanZk.WitnessedCall.Text (streamByte byteOf streamBytes streamBytes_byteRange)
open PanZk.WitnessedCall.RecordBook (map_range_zeros)

set_option autoImplicit false

/-- The final partial word has no high bytes. For an exact multiple
of eight the first unused word is required to be less than one. -/
def KeyWordOk (k j : Nat) (x : Word) : Prop :=
  (j = k / 8 → x.toNat < 2 ^ (8 * (k % 8))) ∧ (k / 8 < j → x = 0#64)

theorem KeyWordOk.zero {k i : Nat} {x : Word} (ok : KeyWordOk k (i / 8) x)
    (ge : k ≤ i) : byteOf x (i % 8) = 0 := by
  have lt : x.toNat < 2 ^ (8 * (i % 8)) := by
    by_cases e : i / 8 = k / 8
    · exact Nat.lt_of_lt_of_le (ok.1 e) (Nat.pow_le_pow_right (by decide) (by omega))
    · rw [ok.2 (by omega)]
      exact Nat.pow_pos (by decide)
  rw [byteOf, Nat.div_eq_of_lt lt, Nat.zero_mod]

/-- The bytes compared by region 28 come from exactly the same cells as
the checked words. This holds for both parities of the path pointer. -/
theorem agent_key_path {mem : Heap} {p : Word}
    (tag : (mem p).1 = 1#64) (len : (mem p).2.toNat ≤ 32)
    (words : ∀ j, j < 4 → KeyWordOk (mem p).2.toNat j ((keyBlock mem p).words.getD j 0#64)) :
    PathAt mem p [.key (streamBytes mem (p + 1#64) 0 (mem p).2.toNat)] := by
  refine ⟨?_, trivial⟩
  simp only [SegAt, streamBytes, List.length_map, List.length_range]
  refine ⟨len, streamBytes_byteRange _ _ _ _, Prod.ext tag (by simp), ?_⟩
  apply map_range_zeros _ _ _ len
  intro i lo hi
  rw [Nat.zero_add]
  have ok := words (i / 8) (by omega)
  have zero := ok.zero lo
  rcases (show i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 2 ∨ i / 8 = 3 by omega) with h | h | h | h
  · simpa [streamByte, h, show i / 16 = 0 by omega, show i % 16 < 8 by omega, keyBlock,
      Dg.words] using zero
  · simpa [streamByte, h, show i / 16 = 0 by omega, show ¬ i % 16 < 8 by omega, keyBlock,
      Dg.words] using zero
  · simpa [streamByte, h, show i / 16 = 1 by omega, show i % 16 < 8 by omega, keyBlock,
      Dg.words] using zero
  · simpa [streamByte, h, show i / 16 = 1 by omega, show ¬ i % 16 < 8 by omega, keyBlock,
      Dg.words] using zero

#assert_std_axioms agent_key_path
#print axioms agent_key_path
end PanZk.Zkvm.SolanaSquared.DirectoryWebChild
