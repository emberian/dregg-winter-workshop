import SolanaLift.Refine.Run
import SolanaLift.Refine.Loaded
import SolanaLift.Transfer

/-!
# The Transfer leaf, run by the runtime model's interpreter

`relation_executes` proves that a step in the relation of the emitted
circuit is a successful run of trjitt's machine on the certified program.
With a `RuntimeCertificate` (so `ProgRel` holds between trjitt's program and
the program `Svm.Elf.load` produces) and `runRefinesWithoutSyscalls`, the
same step is a completed `Svm.run` of the runtime's program, returning zero,
whose input region holds the successor state.

The remaining hypothesis is `start`: the `Svm` state the run begins in is
related to trjitt's scenario state. Who discharges it: the next step of this
lane, relating `Svm.Program.initState` on the runtime's serialization of the
instruction to `Trjitt.MainnetBench.scenarioVm` with the r2 the runtime
passes (the instruction-data address, `provide_instruction_data_offset_in_vm_r2`).
-/

namespace SolanaLift.Refine
open Trjitt Trjitt.Sbpf SolanaLift SolanaLift.Transfer PanZk.Zkvm.WordCompile PanZk.Zkvm.CycleSound

theorem relation_runs_on_svm {s x t : List Word} (rel : Relation transferStep ports s x t)
    {f : Svm.FeatureSet} {elf : ByteArray} (rc : RuntimeCertificate f elf) {n : UInt64}
    {b : ByteArray} (ser : Input n b s x) {σ : Type} (h : Svm.SyscallHandler σ) (env : σ)
    (cu : Int64) (budget : 76 ≤ cu.toInt) (r2 : UInt64) (sv : Svm.VmState)
    (start : StateRel (rc.loaded.toProgram f)
      (MainnetBench.scenarioVm rc.trj.image rc.trj.prog b cu r2) sv) :
    ∃ sv', Svm.run (rc.loaded.toProgram f) h sv env = .exit sv' env ∧
      sv'.getReg 0 = 0 ∧ ∃ r, sv'.mem.input = #[r] ∧ Input n r.data t x := by
  obtain ⟨out, run, r0, -, post, -⟩ :=
    relation_executes rel rc.trj ser defaultSyscallHandler cu 0 budget r2
  obtain ⟨sv', hrun, hs'⟩ :=
    runRefinesWithoutSyscalls rc.trj.prog _ h _ _ out sv env rc.progRel start run
  refine ⟨sv', hrun, ?_, ?_⟩
  · rw [← hs'.reg 0 (by decide)]
    exact r0
  · obtain ⟨r, hin, -, hdata, -⟩ := hs'.mem.input
    exact ⟨r, hin, hdata ▸ post⟩

end SolanaLift.Refine
