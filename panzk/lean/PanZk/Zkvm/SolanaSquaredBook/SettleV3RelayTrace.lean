-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.SettleV3RelaySound
import PanZk.Zkvm.TransparentMachineTrace
import PanZk.Zkvm.LastProofAccepted

/-!
# A relay trace at the last proof's public words

The 192-bit field rows, links, actual wide state entry, and wiring
equalities here are extraction obligations. They refer to one trace
and to the streams of this very table. The result is acceptance of
the registered child at the 32 words that the vault reads.
-/
namespace PanZk.Zkvm.SolanaSquared.Book.Relay

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SemVmLinks PanZk.Zkvm.SemVmField192
open PanZk.Zkvm.TransparentMachine (machineBook machineBook_over192 machineBook_costs)
open PanZk.Zkvm.TransparentDuplex (realSponge)
open PanZk.Zkvm.LastProofSteps (Circuit Whole)
open PanZk.Zkvm.SolanaSquared.Fold (entryWord varying)
open PanZk.Zkvm.TransparentRun (Streams VOp)
open Dsig.BinField (bin192)

set_option autoImplicit false

/-- The public order of custody, with the relay entry at 9. -/
def shown : LastProofSteps.Shown := { LastProofSteps.Shown.custody with fixed := [(0,9), (1,0), (2,0), (3,2^32), (10,0)] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem compatible (pins : Pins) : ∀ s ∈ (book pins).srcs, over192 (SemReg.compile s) = true := by
  intro s hs
  rcases List.mem_append.mp hs with h | h
  · exact machineBook_over192 s h
  · rw [List.mem_singleton.mp h]
    apply over192_of_rowless
    rfl

private theorem costs (pins : Pins) : ∀ s ∈ (book pins).srcs, 1 ≤ s.cost ∧ s.cost < 2 ^ 64 := by
  intro s hs
  rcases List.mem_append.mp hs with h | h
  · exact machineBook_costs s h
  · rw [List.mem_singleton.mp h]
    change 1 ≤ (1 : Nat) ∧ 1 < 2 ^ 64
    decide

def publicWords (T : Trace) : List Word :=
  frame (dgAt ((stateEntryArgs custodyAbi false).map T.entry) 0)
    (dgAt (entryPreRoots.map T.entry) 0) (dgAt (entrySettledRoots.map T.entry) 0)
    ((stateEntryOuts custodyAbi false).map T.entry)

/-- The relay trace gives an accepted registered child, preserving all
words of its state projection, or a specific descriptor collision. -/
theorem trace_sound (room span : Registered) (T : Trace)
    (abi : T.stateAbi = some custodyAbi) (plain : T.obl = false)
    (entrySat : (stateEntryCircuit custodyAbi false).Sat T.entry)
    (en : T.entry entryWEn = BitVec.allOnes 64) (copy : T.RootCopy (stateEntryRecord custodyAbi false))
    (sat : ∀ l ∈ tableLanes T.tabs, l.1 ∈ (book ⟨room.name, span.name⟩).srcs ∧
      (SemReg.compile l.1).circuit.Sat l.2 ∧ FieldSat192 (SemReg.compile l.1) l.2)
    (links : T.LinksOk (book ⟨room.name, span.name⟩))
    (hash : ∀ io, T.spongeRel io → realSponge 12 0x1f io)
    (reg : T.entry entryWRegion = 9#64) (ok : T.entry entryWStatus = 0#64) :
    (Collision (heapOf T.arena) room ∨ Accepted room 0#64 (publicWords T)) ∨
    (Collision (heapOf T.arena) span ∨ Accepted span 9#64 (publicWords T)) := by
  have lanes := (links_sound192 _ (compatible _) (costs _) T sat links).1
  obtain ⟨m, hm, eq⟩ := copy_gives_root T _ copy
  have h0 := congrArg List.head? eq
  simp [stateEntryRecord, entryRecord, CompiledSemRegion.record, en] at h0
  have run := bookSem_mono _ _ hash _ (lanes m hm h0.symm)
  rw [← eq, stateEntry_record] at run
  have out := relay_sound room span run reg ok
  have arena := arena_gives_entry T links.arena
  rw [Trace.entryPorts, abi, plain] at arena
  obtain ⟨root, outputs⟩ := (stateEntry_reads custodyAbi false T.entry entrySat _ arena).2.1 ok
  have outs : (stateEntryOuts custodyAbi false).map T.entry =
      (List.range 20).map (spineWord (heapOf T.arena) (heapOf T.arena (T.entry entryWRet0)).2) := by
    rw [stateEntryOuts, List.map_map]
    exact List.map_congr_left fun i hi => outputs i (List.mem_range.mp hi)
  unfold publicWords
  rw [root, outs]
  exact out

/-- Wiring copies are checked by the compiler. The fixed words are the
entry number and success bit in the absorbed header. -/
theorem public_eq {progs : List (List (VOp bin192))} {C : Circuit} {H : LastProofSteps.Hashing} {stmt : List Nat} {S : Streams}
    (h : Whole progs C H stmt S) (hp : shown.prog C.header ∈ progs)
    (hc : C.stmt = shown.order.map (C.header + ·)) (T : Trace)
    (fixed : ∀ i, i < 39 → i ∉ varying 39 → T.entry (entryWord 4 i) = S 0 (C.header + i))
    (varies : ∀ i ∈ varying 39, ∃ w, (i,w) ∈ C.wiring ∧ T.entry (entryWord 4 i) = S 0 w) :
    T.entry entryWRegion = 9#64 ∧ T.entry entryWStatus = 0#64 ∧
    publicWords T = (List.range 32).map fun j => BitVec.ofNat 64 (stmt.getD j 0) := by
  obtain ⟨words, pins⟩ := h.shown shown hp hc
  refine ⟨(fixed 0 (by decide) (by decide)).trans (pins (0,9) (by decide)),
    (fixed 10 (by decide) (by decide)).trans (pins (10,0) (by decide)), ?_⟩
  have projection : publicWords T = (List.range 32).map fun j => T.entry (entryWord 4 (shown.order.getD j 0)) := by rfl
  rw [projection]
  apply List.map_congr_left
  intro j hj
  have hj' := List.mem_range.mp hj
  have v := (by decide : ∀ j, j < 32 → shown.order.getD j 0 ∈ varying 39) j hj'
  obtain ⟨w, hw, e⟩ := varies _ v
  exact e.trans ((h.wiring _ w hw).symm.trans (words j hj'))

open Dsig.Piop Dsig.Piop.Twist Dsig.Piop.Twist.Shared Dsig.LastProof
open PanZk.Zkvm.LastProofSteps (pubOf colsOf Fixed Counted accepted_whole)

/-- The last proof's table and one extracted binary trace. The wiring
positions here are in the streams recovered from that very table.
Neither the binary opening nor the outer one alone implies these
trace premises. The fixed columns and the links must be established. -/
theorem accepted_relay {E : Type} [LawfulIntegralDomain E] [DecidableEq E]
    (room span : Registered) (progs : List (List (VOp bin192))) (C : Circuit) (H : LastProofSteps.Hashing)
    (hc : C.check progs = true) (hok : H.ok C.base C.k = true) (hpl : H.placed C = true)
    (showing : shown.prog C.header ∈ progs) (order : C.stmt = shown.order.map (C.header + ·))
    (stmt : List Nat) (table : Nat → E) (p : Nat) (hp : 81 < p)
    (hinj : ∀ a b : Nat, a < p → b < p → (natToRing a : E) = natToRing b → a = b)
    (hfix : Fixed C H table) (c : CoinsH E) (pr : SentH E)
    (h : AcceptsH C.k C.nch (pubOf stmt) (colsOf C) table c pr)
    (T : Trace) (abi : T.stateAbi = some custodyAbi) (plain : T.obl = false)
    (entrySat : (stateEntryCircuit custodyAbi false).Sat T.entry)
    (en : T.entry entryWEn = BitVec.allOnes 64) (copy : T.RootCopy (stateEntryRecord custodyAbi false))
    (sat : ∀ l ∈ tableLanes T.tabs, l.1 ∈ (book ⟨room.name, span.name⟩).srcs ∧
      (SemReg.compile l.1).circuit.Sat l.2 ∧ FieldSat192 (SemReg.compile l.1) l.2)
    (links : T.LinksOk (book ⟨room.name, span.name⟩))
    (hash : ∀ io, T.spongeRel io → realSponge 12 0x1f io)
    (fixed : ∀ i, i < 39 → i ∉ varying 39 → T.entry (entryWord 4 i) = C.streams (memWord table) 0 (C.header + i))
    (varies : ∀ i ∈ varying 39, ∃ w, (i,w) ∈ C.wiring ∧ T.entry (entryWord 4 i) = C.streams (memWord table) 0 w) :
    let words := (List.range 32).map fun j => BitVec.ofNat 64 (stmt.getD j 0)
    Counted C H stmt table c pr ∨ (Whole progs C H stmt (C.streams (memWord table)) ∧ (
    (Collision (heapOf T.arena) room ∨ Accepted room 0#64 words) ∨
    (Collision (heapOf T.arena) span ∨ Accepted span 9#64 words))) := by
  rcases accepted_whole progs C H hc hok hpl stmt table p hp hinj hfix c pr h with whole | bad
  · obtain ⟨reg, ok, eq⟩ := public_eq whole showing order T fixed varies
    have result := trace_sound room span T abi plain entrySat en copy sat links hash reg ok
    rw [eq] at result
    exact .inr ⟨whole, result⟩
  · exact .inl bad

#assert_std_axioms compatible costs trace_sound public_eq accepted_relay
end PanZk.Zkvm.SolanaSquared.Book.Relay
