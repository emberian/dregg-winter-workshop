-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.AgentFulfilBookBound
import PanZk.Zkvm.AgentFulfilBookFacts

/-! # Public statement of a successful fulfilment state entry

The entry and every linked lane use the same heap and sponge. The entry
circuit reads the settled root and all seventeen outputs from the return
pointer of the lane to which the entry record is linked.
-/

namespace PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.FpPcsLink (relocate region)
open PanZk.Zkvm.MlDsaBook (IsPerm)

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

private theorem source_cost (rid : Nat) (name : String) (cost nc : Nat) (p : SP Nat) :
    (SP.regionC rid name cost nc p).cost = cost := by
  unfold SP.regionC
  dsimp only
  split <;> rfl

private theorem moved_costs (off : Nat) (b : SemBook) :
    (relocate off b).map SemSrc.cost = b.srcs.map SemSrc.cost := by
  unfold relocate
  rw [List.map_map]
  exact List.map_congr_left fun _ _ => source_cost _ _ _ _ _

open PanZk.Zkvm.MlDsaBook PanZk.WitnessedCall.RecordBook in
theorem fulfil_costs : checkBookCosts book = true := by
  unfold checkBookCosts
  have reduceCosts (xs : List SemSrc) : xs.all (fun s => decide (1 ≤ s.cost ∧ s.cost < 2 ^ 64)) =
      (xs.map SemSrc.cost).all (fun n => decide (1 ≤ n ∧ n < 2 ^ 64)) := by rw [List.all_map]; rfl
  rw [reduceCosts]
  simp only [book, publicHttpsSrcs, List.map_append, moved_costs,
    PanZk.WitnessedCall.Quorum.book, spongeSrc, zetaSrc, nttSrc, chalSrc, unpackSrc,
    fieldSrc, blockSrc, rejectSrc, ballSrc, hintSrc, recordBook, rootSrc, kdfSrc, recStartSrc,
    chunkSrc, recEndSrc, SP.region, List.map_cons, List.map_nil, SemM.regionC, source_cost]
  decide

/-- Interpret the linked entry circuit at its actual public inputs and outputs. -/
theorem saysFulfil_of_state_entry {H : Comp} {Q : Asked} {sponge : SpongeRel}
    (hp : IsPerm sponge) (hs : IsComp H Q sponge) (obl : Bool)
    (mem : Heap) (lanes : List (SemSrc × (Nat → BitVec 64)))
    (hSat : ∀ l ∈ lanes, l.1 ∈ book.srcs ∧ (compile l.1).circuit.Sat l.2 ∧ (compile l.1).FieldSat l.2)
    (hExec : ∀ l ∈ lanes, ∀ p ∈ (compile l.1).execPorts, (l.2 p.en).getLsbD 0 = true →
      ∃ m ∈ lanes, p.vals.map l.2 = (compile m.1).record.map m.2)
    (hArena : ∀ l ∈ lanes, ∀ p ∈ (compile l.1).arenaPorts, (l.2 p.en).getLsbD 0 = true →
      ∃ a, p.addr = some a ∧ p.vals.map l.2 = [(mem (l.2 a)).1, (mem (l.2 a)).2])
    (hHash : ∀ l ∈ lanes, ∀ p ∈ (compile l.1).hashPorts, (l.2 p.en).getLsbD 0 = true → sponge (p.vals.map l.2))
    (hTable : ∀ l ∈ lanes, ∀ tp, Effect.tread tp ∈ (compile l.1).effects → (l.2 tp.en).getLsbD 0 = true →
      ∃ j < tp.tbl.length, l.2 tp.key = BitVec.ofNat 64 j ∧ tp.vals.map l.2 = tp.tbl.getD j [])
    (we : Nat → BitVec 64)
    (hEntrySat : (stateEntryCircuit abi obl).Sat we)
    (hwe : we entryWEn = BitVec.allOnes 64)
    (hRoot : ∃ m ∈ lanes, (stateEntryRecord abi obl).map we = (compile m.1).record.map m.2)
    (hEntryArena : ∀ p ∈ stateEntryArenaPorts abi obl, (we p.en).getLsbD 0 = true →
      ∃ a, p.addr = some a ∧ p.vals.map we = [(mem (we a)).1, (mem (we a)).2])
    (hEntryReg : we entryWRegion = 0#64) (hOk : we entryWStatus = 0#64) :
    SaysFulfil H Q (Closing.statementAt (dgAt ((stateEntryArgs abi obl).map we) 0)
      (dgAt (entryPreRoots.map we) 0) (dgAt (entrySettledRoots.map we) 0)
      ((stateEntryOuts abi obl).map we)) := by
  have run := stateEntry_sound book abi obl (checkBookCosts_sound fulfil_costs) mem sponge lanes
    hSat hExec hArena hHash hTable we hwe hRoot
  obtain ⟨_, hOkRead, _, _⟩ := stateEntry_reads abi obl we hEntrySat mem hEntryArena
  obtain ⟨hSettled, hOuts⟩ := hOkRead hOk
  refine ⟨mem, sponge, _, hp, hs, run, hEntryReg, hOk, ?_⟩
  have outs : (stateEntryOuts abi obl).map we =
      (List.range 17).map (spineWord mem (mem (we entryWRet0)).2) := by
    simp only [stateEntryOuts, abi, List.map_map]
    exact List.map_congr_left fun j hj => hOuts j (List.mem_range.mp hj)
  rw [outs, hSettled]
  rfl

#assert_std_axioms fulfil_costs saysFulfil_of_state_entry

end PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook
