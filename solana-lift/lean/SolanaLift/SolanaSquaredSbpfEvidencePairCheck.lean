-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SolanaSquaredSbpfEvidencePairReceiver

/-! The three counter columns of the paid init / add-seven rehearsal.
The four payload words are the payer address written during initialization.
This is a witness for the cell checks, not a replay of a proof or a vault. -/

namespace SolanaLift.SolanaSquared.SbpfGeneral.Pair.CounterCells

open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.SbpfEvidence.PairBook

set_option autoImplicit false

private def owner := 0xc0c0c0c0c0c0c0c0#64
private def key := 0xc1c1c1c1c1c1c1c1#64
private def payer := [0xe4141729e3a306af#64,0x19cd159b9cc156f3#64,
  0xbe77aa62666eec51#64,0x1d348393287f5407#64]

private def counter : Heap := fun i =>
  let j := i.toNat % 16
  let group := i.toNat / 16
  if group ≥ 3 then (owner,owner)
  else if j = 0 then (0x100ff#64,if group = 2 then 0x100ff#64 else 0x28000100ff#64)
  else if j < 5 then (key,key)
  else if j < 9 then (owner,owner)
  else if j = 9 then (5000000#64,5000000#64)
  else if j = 10 then (40#64,40#64)
  else if j = 15 then (0#64,if group = 0 then 0#64 else 7#64)
  else
    let w := payer.getD (j-11) 0#64
    (if group = 1 then w else 0#64,w)

private def Check (m : Heap) := Joined m 0#64 16#64 32#64 48#64

set_option maxRecDepth 4096 in
theorem counterChecked : Check counter := by
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · intro i hi
    simp only [fixed,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      unfold Stable linkedCell MatchCell <;> decide +kernel
  · decide +kernel
  · unfold Flags; decide +kernel
  · decide +kernel
  · unfold linkedCell MatchCell; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro k hk
    change k < 5 at hk
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;>
      unfold DataCell linkedCell MatchCell <;> decide +kernel

set_option maxRecDepth 4096 in
theorem counterAccounting :
    image counter 0#64 true = image counter 16#64 false ∧
    image counter 16#64 true = image counter 32#64 true ∧
    (image counter 32#64 true).data = payer ++ [7#64] ∧
    changed counter 0#64 = 5#64 ∧ changed counter 16#64 = 2#64 ∧
    changed counter 32#64 = 5#64 :=
  ⟨(images counterChecked).2.1,(images counterChecked).2.2,by decide +kernel⟩

open PanZk.Zkvm.SolanaSquared.SbpfEvidence (AccountRow accountHeader guestHashSpec headDgOf)

private def programKey : Dg := ⟨owner,owner,owner,owner⟩

private def counterRow : AccountRow :=
  let plain := PanZk.Zkvm.SolanaSquared.SbpfEvidence.Holding.mk false false 0#64 0#64
  ⟨⟨1#64,3#64,1#64,⟨key,key,key,key⟩,programKey,32#64,1#64,true,0#64,0#64,
     accountHeader counter 32#64 false,accountHeader counter 32#64 true,false⟩,
   ⟨plain,plain,guestHashSpec 1#64 programKey Dg.zero 0#64,
     guestHashSpec 1#64 programKey (headDgOf payer) 7#64⟩⟩

set_option maxRecDepth 4096 in
/-- Both guest digest preimages, with a zeroed initial account and
the recorded payer key followed by seven in the final account. -/
theorem counterDigests : Digests counter counterRow := by
  have old : image counter 32#64 false = ⟨programKey,5000000#64,40#64,Dg.zero.words ++ [0#64]⟩ := rfl
  have last : image counter 32#64 true =
      ⟨programKey,5000000#64,40#64,(headDgOf payer).words ++ [7#64]⟩ := rfl
  change guestHashSpec 1#64 programKey Dg.zero 0#64 = (image counter 32#64 false).hash (some 1#64) ∧
    guestHashSpec 1#64 programKey (headDgOf payer) 7#64 = (image counter 32#64 true).hash (some 1#64)
  rw [old,last]
  exact ⟨rfl,rfl⟩

private def patch (i old new : Word) : Heap := fun j => if j = i then (old,new) else counter j

theorem badFlags :
    ¬ Check (patch 0#64 0x100ff#64 0x29000100ff#64) ∧
    ¬ Check (patch 16#64 0x28000100ff#64 0x28000100ff#64) ∧
    ¬ Check (patch 16#64 0xff#64 0x28000100ff#64) ∧
    ¬ Check (patch 32#64 0x100ff#64 0x28000100ff#64) ∧
    ¬ Check (patch 16#64 0x100ff#64 0x27000100ff#64) := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> intro h <;> exact absurd h.flags (by unfold Flags; decide +kernel)

theorem badImages :
    ¬ Check (patch 27#64 0#64 0xe4141729e3a306af#64) ∧
    ¬ Check (patch 47#64 0#64 0#64) ∧
    ¬ Check (patch 25#64 5000001#64 5000000#64) ∧
    ¬ Check (patch 21#64 0#64 owner) ∧
    ¬ Check (patch 26#64 41#64 40#64) := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> intro h
  · exact absurd (h.data 0 (by decide)).1 (by unfold linkedCell MatchCell; decide +kernel)
  · exact absurd (h.data 4 (by decide)).1 (by unfold linkedCell MatchCell; decide +kernel)
  · exact absurd h.lam (by unfold linkedCell MatchCell; decide +kernel)
  · exact absurd (h.header 5 (by decide)) (by unfold Stable linkedCell MatchCell; decide +kernel)
  · exact absurd (h.header 10 (by decide)) (by unfold Stable linkedCell MatchCell; decide +kernel)

#assert_std_axioms counterChecked counterAccounting counterDigests badFlags badImages

end SolanaLift.SolanaSquared.SbpfGeneral.Pair.CounterCells
