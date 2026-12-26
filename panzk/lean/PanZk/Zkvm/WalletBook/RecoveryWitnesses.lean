-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.WalletBook.Keys
import PanZk.Zkvm.WalletBook.Tell

/-! # Witnesses for the recovery book

The replacement list has no signing duty. Its header and every device
block must still be queried. With both thresholds checked, the list
determines a fitting request for a slot. The heap part below constructs
the return value read by the recovery formula's caller. -/

namespace PanZk.Zkvm.WalletBook

open PanZk.Zkvm.SolanaSquared.Book (Word Dg Comp Asked ChainIn chain)
open PanZk.Zkvm.SemBookWP (Heap)
open PanZk.Bushel.GuardedWallet (KeysetFits SlotFits)
open PanZk.Bushel.PqSmartWallet (Slot Keyset)
open PanZk.Bushel.PqQuorumWallet (keysetBlocks KeysetIn SlotIn)

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {a b n : Word} {ds : List Dg}

/-- Construct the list witness directly from a checked header and the
queries. Both positive thresholds are against the actual device count. -/
theorem newKeys_from_blocks (d : Dg) (count : ds.length = n.toNat)
    (valid : 1#64 ≤ a ∧ a ≤ n ∧ 1#64 ≤ b ∧ b ≤ n)
    (asked : ChainIn H Q Dg.zero (⟨a, b, n, 0#64⟩ :: ds)) :
    NewKeys H Q (chain H (⟨a, b, n, 0#64⟩ :: ds)) d := by
  obtain ⟨ha, han, hb, hbn⟩ := valid
  rw [ChainIn] at asked
  exact ⟨⟨a, b, n, 0#64⟩, ha, han, hb, hbn, asked.1, ds, count, asked.2, rfl,
    [], List.nodup_nil, by decide, fun _ h => absurd h List.not_mem_nil⟩

def requestedSlot (count lane posted : Word) (ks : Keyset) : Slot :=
  ⟨count.toNat, some ⟨lane.toNat, ks, posted.toNat⟩⟩

theorem requestedSlot_fits (count lane posted : Word) {ks : Keyset} (fits : KeysetFits ks 32) :
    SlotFits (requestedSlot count lane posted ks) 32 := by
  refine ⟨count.isLt, ?_⟩
  intro r hr
  cases Option.mem_some_iff.mp hr
  exact ⟨lane.isLt, posted.isLt, fits⟩

/-- Decode the very digest checked by the quorum region into a request
with 32-byte device names. No width or fit premise on a decoded slot. -/
theorem replacement_slot (count lane posted : Word) (len : ds.length = n.toNat)
    (valid : 1#64 ≤ a ∧ a ≤ n ∧ 1#64 ≤ b ∧ b ≤ n)
    (asked : ChainIn H Q Dg.zero (⟨a, b, n, 0#64⟩ :: ds)) :
    ∃ ks : Keyset, ks.wellFormed = true ∧
      chain H (⟨a, b, n, 0#64⟩ :: ds) = chain H (keysetBlocks ks) ∧
      SlotFits (requestedSlot count lane posted ks) 32 ∧ SlotIn H Q (requestedSlot count lane posted ks) := by
  obtain ⟨ks, wf, fits, queried, he⟩ := (newKeys_from_blocks Dg.zero len valid asked).sound
  refine ⟨ks, wf, he, requestedSlot_fits count lane posted fits, ?_⟩
  intro r hr
  cases Option.mem_some_iff.mp hr
  exact queried

/-- Two cons cells followed by the two halves of a digest. Write at
arbitrary disjoint addresses and preserve the rest of the heap. -/
def returnCells (mem : Heap) (p s t v next : Word) (acc : Dg) : Heap := fun i =>
  if i = p then (v, s)
  else if i = s then (next, t)
  else if i = t then (acc.a, acc.b)
  else if i = t ^^^ 1#64 then (acc.c, acc.d)
  else mem i

theorem toldAt_returnCells (mem : Heap) (p s t v next : Word) (acc : Dg)
    (distinct : [t ^^^ 1#64, t, s, p].Nodup) :
    toldAt (returnCells mem p s t v next acc) p v next acc := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at distinct
  obtain ⟨⟨h₁, h₂, h₃⟩, ⟨h₄, h₅⟩, h₆, _⟩ := distinct
  simp [toldAt, SolanaSquared.Book.recAt, returnCells, h₁, h₂, h₃, h₄, h₅, h₆]

/-- A pointer to the second cell cannot replace the pointer to the first,
and changing the returned digest cannot give the same observation. -/
#tooth tooth_result_pointer_and_digest :
    let mem := returnCells (fun _ => (0#64, 0#64)) 8#64 9#64 10#64 1#64 17#64 ⟨2, 3, 4, 5⟩
    toldAt mem 8#64 1#64 17#64 ⟨2, 3, 4, 5⟩ ∧
      ¬ toldAt mem 9#64 1#64 17#64 ⟨2, 3, 4, 5⟩ ∧ ¬ toldAt mem 8#64 1#64 17#64 ⟨2, 3, 4, 6⟩ := by
  dsimp only
  refine ⟨toldAt_returnCells _ _ _ _ _ _ _ (by decide), fun h => ?_, fun h => ?_⟩
  · exact absurd h.1 (by decide)
  · exact absurd (congrArg Dg.d h.2.2) (by decide)

#assert_std_axioms newKeys_from_blocks requestedSlot_fits replacement_slot toldAt_returnCells
  tooth_result_pointer_and_digest

end PanZk.Zkvm.WalletBook
