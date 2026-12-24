-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.ClosedSound

/-!
# A key that is a program is no key of one

A key of one is told by nothing but that a path of `keyDepth` levels leads from it to the digest of a chain from the number of a generation (`several_is_not_one`). A key that is a
program is made as a key of several is: its chain starts at a block of its own and ends in as many blocks of another as such a path has levels.
-/

namespace PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

variable {H : Comp} {Q : Asked}

/-- **A key that is a program is no key of one.** A one-time signature under it shows a block that was asked whose digest is one of three blocks that
nothing is the digest of but by chance: the block its chain starts at, the block of its tail, or the number of a generation. -/
theorem program_is_not_one (nb : ¬ Broken H Q) {asset : Word} {i : Nat} {vkw : List Dg}
    (hq : ChainIn H Q (progHead asset i) (vkw ++ List.replicate keyDepth progTail)) {j : Nat} {m : Dg} {s : Sig} {path : List Dg}
    (h : SigOk H Q (programKey H i asset vkw) j m s path) : ∃ a b, Q a b ∧ (H a b = progTail ∨ H a b = progHead asset i ∨ H a b = genOf j) := by
  obtain ⟨len, plen, _, _, _, hin, up⟩ := h
  have hE : (ends H s.shown (salted H m s.salt)).length = sigChains := by rw [ends_length, len]
  generalize ends H s.shown (salted H m s.salt) = E at hin up hE
  obtain ⟨hk, ht⟩ := ChainIn.append.1 hq
  rw [programKey, chainFrom_append, ← plen] at up
  rw [← plen] at ht
  rcases path_in_tail nb path ht up with e | e | ⟨a, b, q, e⟩
  · rcases comb_inj nb E.length (Nat.le_refl _) hin hk e with ⟨z, _⟩ | ⟨a, b, q, e | e⟩
    · have z' : (0#64 : Word) = 16#64 := congrArg Dg.a z
      exact absurd z' (by decide)
    · exact ⟨a, b, q, .inr (.inr e)⟩
    · exact ⟨a, b, q, .inr (.inl e)⟩
  · rcases List.eq_nil_or_concat E with rfl | ⟨E', x, rfl⟩
    · exact absurd hE (by decide)
    · rw [List.concat_eq_append] at hin e
      simp only [chainFrom_append] at e
      exact ⟨_, _, (ChainIn.append.1 hin).2.1, .inl e⟩
  · exact ⟨a, b, q, .inl e⟩

#assert_std_axioms program_is_not_one

end PanZk.Zkvm.SolanaSquared.Book
