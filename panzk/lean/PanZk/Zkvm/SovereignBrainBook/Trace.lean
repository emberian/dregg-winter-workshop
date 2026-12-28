-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SovereignBrainBook.Program
import PanZk.Zkvm.TransparentMachineTrace

/-!
# The state entry of the installed brain book

The child verifier uses field rows. The agent regions do not. Check both
against the 192-bit trace and take the wide root record from that same trace.
The two projections below come from the entry's checked arena reads.
-/
namespace PanZk.Zkvm.SolanaSquared.Sovereign.BrainBook

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SemVmLinks PanZk.Zkvm.SemVmField192
open PanZk.Zkvm.TransparentMachine (machineBook_over192 machineBook_costs)
open PanZk.Zkvm.TransparentDuplex (realSponge)

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

private def moves : List SemSrc := [
  entrySrc, pathSrc, beaconSrc, mailSrc, fundSrc, cutSrc, crankSrc, passSrc,
  collectSrc, lapseSrc, lettersSrc, wordsSrc, withoutSrc, capsSrc, amountsSrc,
  vaultsCutSrc, vaultsDebitSrc, aDuesSrc]

private theorem compatible : ∀ s ∈ brainBook.srcs, over192 (SemReg.compile s) = true := by
  have flat : (moves.all fun s => s.ops.all rowless) = true := by kernel_decide
  intro s hs
  rcases List.mem_append.mp hs with h | h
  · exact machineBook_over192 s h
  · exact over192_of_rowless (List.all_eq_true.mp flat s h)

private theorem costs : ∀ s ∈ brainBook.srcs, 1 ≤ s.cost ∧ s.cost < 2 ^ 64 := by
  have ok : (moves.all fun s => decide (1 ≤ s.cost ∧ s.cost < 2 ^ 64)) = true := by kernel_decide
  intro s hs
  rcases List.mem_append.mp hs with h | h
  · exact machineBook_costs s h
  · exact of_decide_eq_true (List.all_eq_true.mp ok s h)

/-- A satisfied state entry for this program, with the links and sponge of the same trace. -/
structure BrainTrace (T : Trace) (dom : UInt8) : Prop where
  abi : T.stateAbi = some brainAbi
  entrySat : (stateEntryCircuit brainAbi T.obl).Sat T.entry
  en : T.entry entryWEn = BitVec.allOnes 64
  copy : T.RootCopy (stateEntryRecord brainAbi T.obl)
  sat : ∀ l ∈ tableLanes T.tabs, l.1 ∈ brainBook.srcs ∧
    (SemReg.compile l.1).circuit.Sat l.2 ∧ FieldSat192 (SemReg.compile l.1) l.2
  links : T.LinksOk brainBook
  hash : ∀ io, T.spongeRel io → realSponge 12 dom io
  reg : T.entry entryWRegion = BitVec.ofNat 64 rEntry
  ok : T.entry entryWStatus = 0#64

/-- Keep the trace's query relation when opening the agent. Only the child
proof will transport its own call to the full sponge relation. -/
theorem BrainTrace.run {T : Trace} {dom : UInt8} (h : BrainTrace T dom) :
    BookSem brainBook (heapOf T.arena) T.spongeRel
      ⟨T.entry entryWRegion, T.entry entryWArg0, T.entry entryWArg1, T.entry entryWFuelIn,
       T.entry entryWRet0, T.entry entryWFuelOut, T.entry entryWStatus,
       entryPreRoots.map T.entry ++ (stateEntryArgs brainAbi T.obl).map T.entry⟩ ∧
    entrySettledRoots.map T.entry = hashRec (heapOf T.arena) (heapOf T.arena (T.entry entryWRet0)).1 ∧
    (stateEntryOuts brainAbi T.obl).map T.entry =
      (List.range 17).map (spineWord (heapOf T.arena) (heapOf T.arena (T.entry entryWRet0)).2) := by
  have lanes := (links_sound192 _ compatible costs T h.sat h.links).1
  obtain ⟨m, hm, eq⟩ := copy_gives_root T _ h.copy
  have h0 := congrArg List.head? eq
  simp [stateEntryRecord, entryRecord, CompiledSemRegion.record, h.en] at h0
  have run := lanes m hm h0.symm
  rw [← eq, stateEntry_record] at run
  have arena := arena_gives_entry T h.links.arena
  rw [Trace.entryPorts, h.abi] at arena
  obtain ⟨root, outputs⟩ := (stateEntry_reads brainAbi T.obl T.entry h.entrySat _ arena).2.1 h.ok
  refine ⟨run, root, ?_⟩
  rw [stateEntryOuts, List.map_map]
  exact List.map_congr_left fun i hi => outputs i (List.mem_range.mp hi)

#assert_std_axioms BrainTrace.run

end PanZk.Zkvm.SolanaSquared.Sovereign.BrainBook
