-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.SettleV3SpanJointSound
import PanZk.Zkvm.TransparentMachineTrace
import PanZk.Zkvm.LastProofAccepted

/-!
# Candidate projection of a joint span trace

The non-oblivious state statement has 15 base words, 4 arguments and
24 outputs. Keep the original public order and expose all four extra
outputs. The program holding the fixed words must pin entry 24.

As for the relay, these results require the actual extracted trace, its
links, field rows and copies into the same statement. They do not install
a last-proof table, establish extraction or change the live receipt.
-/

namespace PanZk.Zkvm.SolanaSquared.Book.SpanHistory.Joint.Caller

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmLinks PanZk.Zkvm.SemVmField192
open PanZk.Zkvm.TransparentMachine (machineBook machineBook_over192 machineBook_costs)
open PanZk.Zkvm.LastProofSteps (Circuit Whole)
open PanZk.Zkvm.SolanaSquared.Fold (entryWord varying)
open PanZk.Zkvm.TransparentRun (Streams VOp)
open Dsig.BinField (bin192)

set_option autoImplicit false

def projection : LastProofSteps.Shown where
  order := LastProofSteps.Shown.custodySpan.order ++ [39, 40, 41, 42]
  fixed := [(0,24), (1,0), (2,0), (3,2^32), (10,0)]
  own := [8, 9]

theorem exact_width (n : Nat) : projection.covers n = true ↔ n = 43 := by
  refine ⟨fun h => ?_, fun h => h ▸ by decide⟩
  have few : ¬ 43 < n := fun hw => absurd (LastProofSteps.Shown.covers_says h hw) (by decide)
  simp only [LastProofSteps.Shown.covers, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  have := h.2 42 (by decide)
  omega

#tooth projection_controls :
    projection.order.Nodup ∧ projection.order.length = 36 ∧
    projection.order.take 32 = LastProofSteps.Shown.custodySpan.order ∧
    projection.covers 39 = false ∧ LastProofSteps.Shown.custodySpan.covers 43 = false ∧
    (0,9) ∉ projection.fixed ∧ (0,24) ∈ projection.fixed ∧
    (10,0) ∈ projection.fixed ∧ projection.own = [8,9] := by decide

private def Fits (s : SemSrc) : Prop :=
  over192 (SemReg.compile s) = true ∧ 1 ≤ s.cost ∧ s.cost < 2^64

private theorem plain_fits {α : SemTy} (i : Nat) (name : String) (w : Nat) (p : SemM (W α)) :
    Fits (SemM.regionC i name 1 w p) := by
  obtain ⟨eq, _, _, empty⟩ := semRegionC_no_slots i name 1 w p
  rw [eq]
  refine ⟨over192_of_nil ?_, Nat.le_refl 1, show 1 < 2^64 by decide⟩
  change (SemReg.run2 _).2.bx = []
  rw [SemReg.run2_snd]
  exact empty

attribute [local irreducible] SemM.regionC in
private theorem fits (fixed : Dg) : ∀ s ∈ (book fixed).srcs, Fits s := by
  intro s h
  rcases List.mem_append.mp h with h | h
  · rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · exact ⟨machineBook_over192 s h, machineBook_costs s h⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact plain_fits ..
    · simp only [Keep.sources, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl <;> exact plain_fits ..
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> exact plain_fits ..

def traceWords (T : Trace) : List Word :=
  (stateEntryArgs abi false).map T.entry ++ entryPreRoots.map T.entry ++
    entrySettledRoots.map T.entry ++ (stateEntryOuts abi false).map T.entry

/-- Copies from the header and wiring pin every public word. The input
is exactly 36 words, so no truncated list can use the default value. -/
theorem from_whole {progs : List (List (VOp bin192))} {C : Circuit}
    {hashes : LastProofSteps.Hashing} {ws : List Word} {S : Streams}
    (width : ws.length = 36) (h : Whole progs C hashes (ws.map BitVec.toNat) S)
    (pins : projection.prog C.header ∈ progs) (order : C.stmt = projection.order.map (C.header + ·))
    (T : Trace)
    (held : ∀ i, i < 43 → i ∉ varying 43 → T.entry (entryWord 4 i) = S 0 (C.header + i))
    (wired : ∀ i ∈ varying 43, ∃ w, (i,w) ∈ C.wiring ∧ T.entry (entryWord 4 i) = S 0 w) :
    T.entry entryWRegion = 24#64 ∧ T.entry entryWStatus = 0#64 ∧ traceWords T = ws := by
  obtain ⟨words, fixed⟩ := h.shown projection pins order
  refine ⟨(held 0 (by decide) (by decide)).trans (fixed (0,24) (by decide)),
    (held 10 (by decide) (by decide)).trans (fixed (10,0) (by decide)), ?_⟩
  have project : traceWords T =
      (List.range 36).map fun j => T.entry (entryWord 4 (projection.order.getD j 0)) := by rfl
  rw [project]
  apply List.ext_getElem
  · simp [width]
  intro j hj hk
  have bound : j < 36 := by omega
  have v := (by decide : ∀ j, j < 36 → projection.order.getD j 0 ∈ varying 43) j bound
  obtain ⟨w, hw, e⟩ := wired _ v
  rw [List.getElem_map, List.getElem_range, e, ← h.wiring _ w hw, words j bound]
  simp [List.getD_eq_getElem?_getD, hk]

/-- All lanes, including the original transparent verifier, are checked in
the same candidate. The trace returns the exact 36-word projection. -/
theorem trace_run {H : Comp} {Q : Asked} {P : Permutation} {sp : SpongeRel} (fixed : Dg)
    (hs : IsComp H Q sp) (hp : IsPerm P sp) (hk : MlDsaBook.IsPerm sp)
    (T : Trace) (state : T.stateAbi = some abi) (plain : T.obl = false)
    (entrySat : (stateEntryCircuit abi false).Sat T.entry) (en : T.entry entryWEn = BitVec.allOnes 64)
    (copy : T.RootCopy (stateEntryRecord abi false))
    (sat : ∀ l ∈ tableLanes T.tabs, l.1 ∈ (book fixed).srcs ∧
      (SemReg.compile l.1).circuit.Sat l.2 ∧ FieldSat192 (SemReg.compile l.1) l.2)
    (links : T.LinksOk (book fixed)) (hash : ∀ io, T.spongeRel io → sp io)
    (reg : T.entry entryWRegion = 24#64) (ok : T.entry entryWStatus = 0#64) :
    ∃ run : Run H Q P (book fixed) sp (heapOf T.arena) fixed (dgAt (entryPreRoots.map T.entry) 0)
        (dgAt ((stateEntryArgs abi false).map T.entry) 0) (T.entry entryWRet0),
      traceWords T = frame run.span.s run.x ∧
      ∃ es d r c m, Records H Q run.span.s run.x es d r c m := by
  have lanes := (links_sound192 (book fixed) (fun s h => (fits fixed s h).1)
    (fun s h => (fits fixed s h).2) T sat links).1
  obtain ⟨m, hm, eq⟩ := copy_gives_root T _ copy
  have enabled := congrArg List.head? eq
  simp [stateEntryRecord, entryRecord, CompiledSemRegion.record, en] at enabled
  have der := bookSem_mono _ _ hash _ (lanes m hm enabled.symm)
  rw [← eq, stateEntry_record] at der
  obtain ⟨run⟩ := book_run hs hp hk der reg ok
  have arena := arena_gives_entry T links.arena
  rw [Trace.entryPorts, state, plain] at arena
  obtain ⟨root, outputs⟩ := (stateEntry_reads abi false T.entry entrySat _ arena).2.1 ok
  have outs : (stateEntryOuts abi false).map T.entry =
      (List.range 24).map (spineWord (heapOf T.arena) (heapOf T.arena (T.entry entryWRet0)).2) := by
    rw [stateEntryOuts, List.map_map]
    exact List.map_congr_left fun i hi => outputs i (List.mem_range.mp hi)
  refine ⟨run, ?_, run.records_proved⟩
  unfold traceWords
  rw [root, outs]
  exact run.public_eq

open Dsig.Piop Dsig.Piop.Twist Dsig.Piop.Twist.Shared Dsig.LastProof
open PanZk.Zkvm.LastProofSteps (pubOf colsOf Fixed Counted accepted_whole)

/-- Conditional last-proof receiver. As in the relay we require the
trace and its links, fixed columns and copies of its entry from the
recovered streams. This relates a compatible run to the public words.
It does not extract a trace or identify a unique private execution.
The original counted failures remain explicit. -/
theorem accepted_joint {E : Type} [LawfulIntegralDomain E] [DecidableEq E]
    {H : Comp} {Q : Asked} {P : Permutation} {sp : SpongeRel} (fixed : Dg)
    (hs : IsComp H Q sp) (hp : IsPerm P sp) (hk : MlDsaBook.IsPerm sp)
    (progs : List (List (VOp bin192))) (C : Circuit) (hashes : LastProofSteps.Hashing)
    (hc : C.check progs = true) (hok : hashes.ok C.base C.k = true) (hpl : hashes.placed C = true)
    (pins : projection.prog C.header ∈ progs) (order : C.stmt = projection.order.map (C.header + ·))
    (ws : List Word) (width : ws.length = 36) (table : Nat → E) (p : Nat) (large : 81 < p)
    (inj : ∀ a b : Nat, a < p → b < p → (natToRing a : E) = natToRing b → a = b)
    (fix : Fixed C hashes table) (c : CoinsH E) (pr : SentH E)
    (h : AcceptsH C.k C.nch (pubOf (ws.map BitVec.toNat)) (colsOf C) table c pr)
    (T : Trace) (state : T.stateAbi = some abi) (plain : T.obl = false)
    (entrySat : (stateEntryCircuit abi false).Sat T.entry) (en : T.entry entryWEn = BitVec.allOnes 64)
    (copy : T.RootCopy (stateEntryRecord abi false))
    (sat : ∀ l ∈ tableLanes T.tabs, l.1 ∈ (book fixed).srcs ∧
      (SemReg.compile l.1).circuit.Sat l.2 ∧ FieldSat192 (SemReg.compile l.1) l.2)
    (links : T.LinksOk (book fixed)) (hash : ∀ io, T.spongeRel io → sp io)
    (held : ∀ i, i < 43 → i ∉ varying 43 →
      T.entry (entryWord 4 i) = C.streams (memWord table) 0 (C.header + i))
    (wired : ∀ i ∈ varying 43, ∃ w, (i,w) ∈ C.wiring ∧
      T.entry (entryWord 4 i) = C.streams (memWord table) 0 w) :
    Counted C hashes (ws.map BitVec.toNat) table c pr ∨
      (Whole progs C hashes (ws.map BitVec.toNat) (C.streams (memWord table)) ∧
        ∃ run : Run H Q P (book fixed) sp (heapOf T.arena) fixed (dgAt (entryPreRoots.map T.entry) 0)
            (dgAt ((stateEntryArgs abi false).map T.entry) 0) (T.entry entryWRet0),
          ws = frame run.span.s run.x ∧ CheckedRange run ws ∧
          ∃ es d r a m, Records H Q run.span.s run.x es d r a m) := by
  rcases accepted_whole progs C hashes hc hok hpl (ws.map BitVec.toNat) table p large inj fix c pr h with whole | bad
  · obtain ⟨reg, ok, words⟩ := from_whole width whole pins order T held wired
    obtain ⟨run, eq, records⟩ := trace_run fixed hs hp hk T state plain entrySat en copy sat links hash reg ok
    have same := words.symm.trans eq
    exact .inr ⟨whole, run, same, run.checked_range same, records⟩
  · exact .inl bad

#assert_std_axioms accepts_own_frame rejects_v3 rejects_extra rejects_changed_public_word
#assert_std_axioms rejects_wrong_child rejects_wrong_committee changed_trail padding_edges digest_order
#assert_std_axioms projection_controls different_width exact_width fits from_whole trace_run accepted_joint

end PanZk.Zkvm.SolanaSquared.Book.SpanHistory.Joint.Caller
