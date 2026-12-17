import SolanaLift.Refine.Run
import SolanaLift.Refine.Loaded
import SolanaLift.Refine.Start
import SolanaLift.Transfer

/-!
# The Transfer leaf, run by the runtime model's interpreter

`relation_executes` proves that a step in the relation of the emitted
circuit is a successful run of trjitt's machine on the certified program.
With a `RuntimeCertificate` (so `ProgRel` holds between trjitt's program and
the program `Svm.Elf.load` produces) and `runRefinesWithoutSyscalls`, the
same step is a completed `Svm.run` of the runtime's program, returning zero,
whose first input region holds the successor state. The Transfer path
certificate is for a runtime without `virtual_address_space_adjustments`
(`hv`), whose stack frames have gaps.

`relation_runs_on_svm` takes the related start state as a hypothesis;
`relation_runs_from_initState` discharges it with `start_rel` for one
serialized input region. `SolanaLift.Refine.transfer_bpfExecute` (Execute.lean)
removes the assumption about the region: it starts from the transaction and
the instruction and ends in the account table `Svm.bpfExecute` returns.
-/

namespace SolanaLift.Refine
open Trjitt Trjitt.Sbpf SolanaLift SolanaLift.Transfer PanZk.Zkvm.WordCompile PanZk.Zkvm.CycleSound

theorem relation_runs_on_svm {s x t : List Word} (rel : Relation transferStep ports s x t)
    {f : Svm.FeatureSet} {elf : ByteArray} (rc : RuntimeCertificate f elf) (tc : Decompile.SplToken.Certificate elf)
    (hv : f.active .virtual_address_space_adjustments = false) {n : UInt64}
    {b : ByteArray} (ser : Input n b s x) {σ : Type} (h : Svm.SyscallHandler σ) (env : σ)
    (cu : Int64) (budget : 76 ≤ cu.toInt) (r2 : UInt64) (sv : Svm.VmState)
    (start : StateRel (rc.loaded.toProgram f)
      (MainnetBench.scenarioVm rc.image rc.prog b cu r2) sv) :
    ∃ sv', Svm.run (rc.loaded.toProgram f) h sv env = .exit sv' env ∧
      sv'.getReg 0 = 0 ∧ ∃ h : 0 < sv'.mem.input.size, Input n (sv'.mem.input[0]'h).data t x := by
  obtain ⟨hi, hp⟩ := rc.transfer tc hv
  obtain ⟨out, run, r0, -, -, post, -⟩ :=
    relation_executes rel tc ser defaultSyscallHandler cu 0 budget r2
  rw [hi, hp] at run
  obtain ⟨sv', hrun, hs', -⟩ :=
    runRefinesWithoutSyscalls rc.prog _ h _ _ out sv env rc.progRel start run
  refine ⟨sv', hrun, ?_, ?_⟩
  · rw [← hs'.reg 0 (by decide)]
    exact r0
  · have h0 : 0 < sv'.mem.input.size := by rw [hs'.mem.count]; omega
    exact ⟨h0, (hs'.mem.input 0 h0).data ▸ post⟩

/-- **From the runtime's initial state.** The same, started where `Svm.bpfExecute`
    starts a program: `Svm.Program.initState` with the ELF's read-only image, a zero
    256 KiB stack, a zero heap of at least 32 KiB, one serialized input region holding
    `b`, and r2 as the runtime passes it. The hypotheses on the region (one region
    at offset 0, writable, holding `b`, within its reserved address space) are
    discharged by `transfer_input` for the runtime's own serialization. -/
theorem relation_runs_from_initState {s x t : List Word} (rel : Relation transferStep ports s x t)
    {f : Svm.FeatureSet} {elf : ByteArray} (rc : RuntimeCertificate f elf) (tc : Decompile.SplToken.Certificate elf)
    (hv : f.active .virtual_address_space_adjustments = false) {n : UInt64}
    {b : ByteArray} (ser : Input n b s x) {σ : Type} (h : Svm.SyscallHandler σ) (env : σ)
    (cu : Nat) (hcu : cu < 2 ^ 63) (budget : 76 ≤ cu) (heapSize : Nat) (hheap : 32768 ≤ heapSize)
    (hheap' : heapSize ≤ 2 ^ 32) (r : Svm.InputRegion) (hv0 : r.vaddrOffset = 0)
    (hdata : r.data = b) (hwr : r.writable = true) (hres : b.size ≤ r.addressSpaceReserved)
    (hb : b.size < 2 ^ 32) (r2 : UInt64) (resize : Int) :
    ∃ sv', Svm.run (rc.loaded.toProgram f) h
        ((rc.loaded.toProgram f).initState cu
          { rodata := rc.loaded.image.extract 0 rc.loaded.rodataSz,
            stack := Svm.Bytes.zeros Svm.stackMax, heap := Svm.Bytes.zeros heapSize,
            input := #[r], resizeDelta := resize } r2) env = .exit sv' env ∧
      sv'.getReg 0 = 0 ∧ ∃ h : 0 < sv'.mem.input.size, Input n (sv'.mem.input[0]'h).data t x := by
  have hb76 : (76 : Int64).toInt ≤ (Int64.ofInt cu).toInt := by
    rw [Int64.toInt_ofInt, Int.bmod_eq_of_le (by simp [Int64.size])
      (by simp [Int64.size]; omega)]
    simp; omega
  exact relation_runs_on_svm rel rc tc hv ser h env (Int64.ofInt cu) hb76 r2 _
    (start_rel rc cu hcu heapSize hheap hheap' r b hv0 hdata hwr hres hb r2 resize)

end SolanaLift.Refine
