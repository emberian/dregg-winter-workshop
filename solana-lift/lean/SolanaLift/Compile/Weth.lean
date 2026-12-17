import SolanaLift.Refine.Execute
import Trjitt.Compile.WethProgram

/-!
# The Lean-compiled token transfer, run by the runtime model

trjitt compiles the Lean definition `Trjitt.Compile.wethTransfer` (a 256-bit
balance transfer between two accounts) to an sBPF v3 ELF and proves, as
`Trjitt.Compile.Weth.wethElf_runs_scenario`, that the program its loader and
verifier make of that ELF, started as the runtime starts it, exits normally
within `stepBound` instructions: with r0 = 0 and the input region `credited`
when the input bytes satisfy `Accepts`, and otherwise with a nonzero r0 and
memory unchanged.

This module carries that statement to the runtime model `Svm`:

* `weth_run`: the same run on the program of a `RuntimeCertificate` of the
  compiled ELF (`RuntimeCertificate.same` identifies the two programs), with
  the units spent as an exact count `N ≤ B`.
* `weth_runs_on_svm`: `Svm.run` of the program `Svm.Elf.load` makes of the
  ELF, from the state `Svm.Program.initState` builds on one serialized input
  region, exits with the same r0 and input region after `N ≤ B` units
  (`start_rel`, `runRefinesWithoutSyscalls`).

The hypotheses common to every statement here:

* `h : compileToElf wethTransferLcnf = .ok out` and
  `hB : stepBound out.prog = some B`: the two equations the emitter
  `trjitt-compile` evaluates when it writes the ELF and its bound (the job
  `dregg/weth-transfer-lean` of `scripts/emit-all`).
* `rc : RuntimeCertificate f out.elf`: `certifyRuntime f out.elf` returns it
  when `Svm.Elf.load` accepts the bytes, the runtime's verifier accepts the
  loaded program and `progRelB` holds slot by slot.
-/

namespace SolanaLift.Compile.Weth
open Trjitt Trjitt.Sbpf Trjitt.Lcnf Trjitt.Compile.Weth SolanaLift.Refine

set_option autoImplicit false

/-! ## The meter of a run without syscalls -/

theorem sub_one_le (a : Int) : a - 1 ≤ a := by omega

/-- A step under the handler that stops at every syscall never raises the meter. -/
theorem stepInsn_cu_le (prog : VerifiedProgram) (st : VmState) :
    (stepInsn prog defaultSyscallHandler st).cu.toInt ≤ st.cu.toInt := by
  unfold stepInsn
  by_cases h0 : st.cu ≤ 0
  · simp [h0, StepOutcome.cu]
  have hs := int64_toInt_sub_one h0
  simp only [h0, ite_false]
  split
  · simp [StepOutcome.cu, hs, sub_one_le]
  · split
    · simp [StepOutcome.cu, hs, sub_one_le]
    · rename_i insn _
      cases insn <;> simp only [] <;> (repeat' split) <;>
        (try simp [StepOutcome.cu, VmState.setReg, hs, sub_one_le]; done)
      all_goals
        rename_i heq
        simp only [defaultSyscallHandler, StepOutcome.halt.injEq, reduceCtorEq] at heq
        try (obtain ⟨-, rfl⟩ := heq; simp [StepOutcome.cu, hs, sub_one_le])

/-- A run under the handler that stops at every syscall never raises the meter. -/
theorem runFuel_cu_le (prog : VerifiedProgram) :
    ∀ (n : Nat) (st : VmState),
      (runFuel prog defaultSyscallHandler n st).cu.toInt ≤ st.cu.toInt
  | 0, st => by simp [runFuel, StepOutcome.cu]
  | n + 1, st => by
    have h1 := stepInsn_cu_le prog st
    simp only [runFuel]
    split
    · rename_i c st' heq
      rw [heq] at h1; simpa only [StepOutcome.cu] using h1
    · rename_i st' heq
      rw [heq] at h1; simp only [StepOutcome.cu] at h1
      have := runFuel_cu_le prog n st'
      omega

/-- A meter of `c - N`, read through trjitt's signed counter. -/
theorem cu_sub_of_toInt {c N : Nat} {x : Int64} (hc : c < 2 ^ 63) (hN : N ≤ c)
    (hx : x.toInt = (c : Int) - N) : x = Int64.ofInt (c : Int) - OfNat.ofNat N := by
  apply Int64.toInt_inj.mp
  rw [Int64.toInt_sub, Int64.toInt_ofInt, Int64.toInt_ofNat,
    Int.bmod_eq_of_le (n := (c : Int)) (by simp) (by simp [Int64.size]; omega),
    Int.bmod_eq_of_le (n := (N : Int)) (by simp) (by simp [Int64.size]; omega),
    Int.bmod_eq_of_le (by simp; omega) (by simp; omega), hx]

/-! ## The run on trjitt's machine -/

/-- The certificate's image and program are the ones `compileToElf` loaded. -/
theorem certified {f : Svm.FeatureSet} {out : CompiledElf} (rc : RuntimeCertificate f out.elf)
    (h : compileToElf wethTransferLcnf = .ok out) : out.image = rc.image ∧ out.prog = rc.prog :=
  let s := compileToElf_sound _ _ h
  rc.same s.1 s.2.1

/-- **The certified program on trjitt's machine.** From the runtime's start
    state on input bytes `b` of at least 31216 bytes (the input of this
    program's three accounts and 32 bytes of instruction data), with `cu ≥ B`
    units, the program exits normally after `N ≤ B` units: with r0 = 0 and
    input `credited b` when `Accepts b`, otherwise with a nonzero r0 and the
    input unchanged.

    `h`, `hB`: the emitter's two equations; `rc`: `certifyRuntime`; `hd`, `hcu`,
    `budget`: the invocation (serialized input, meter). -/
theorem weth_run {f : Svm.FeatureSet} {out : CompiledElf} (rc : RuntimeCertificate f out.elf)
    (h : compileToElf wethTransferLcnf = .ok out) {B : Nat} (hB : stepBound out.prog = some B)
    (b : ByteArray) (hd : 31216 ≤ b.size) (cu : Nat) (hcu : cu < 2 ^ 63) (budget : B ≤ cu)
    (r2 : UInt64) :
    ∃ (o : VmState) (N : Nat),
      runFuel rc.prog defaultSyscallHandler B
          (MainnetBench.scenarioVm rc.image rc.prog b (Int64.ofInt cu) r2) = .halt .ok o ∧
        N ≤ B ∧ o.cu = Int64.ofInt (cu : Int) - OfNat.ofNat N ∧
        ((Accepts b ∧ o.getReg 0 = 0 ∧ o.mem.input.data = credited b) ∨
          (¬ Accepts b ∧ o.getReg 0 ≠ 0 ∧ o.mem.input.data = b)) := by
  obtain ⟨hi, hp⟩ := certified rc h
  have hc : (Int64.ofInt (cu : Int)).toInt = cu := by
    rw [Int64.toInt_ofInt, Int.bmod_eq_of_le (by simp [Int64.size]) (by simp [Int64.size]; omega)]
  obtain ⟨o, run, lo, post⟩ := wethElf_runs_scenario out h B hB b hd (Int64.ofInt cu) r2
    (by rw [hc]; exact_mod_cast budget) B (Nat.le_refl _)
  rw [hi, hp] at run
  have hi_le := runFuel_cu_le rc.prog B (MainnetBench.scenarioVm rc.image rc.prog b (Int64.ofInt cu) r2)
  rw [run] at hi_le
  simp only [StepOutcome.cu] at hi_le
  have hst : (MainnetBench.scenarioVm rc.image rc.prog b (Int64.ofInt cu) r2).cu = Int64.ofInt cu := rfl
  rw [hst, hc] at hi_le
  rw [hc] at lo
  refine ⟨o, (cu - o.cu.toInt).toNat, run, by omega,
    cu_sub_of_toInt hcu (by omega) (by omega), ?_⟩
  rcases post with ⟨a, r0, m⟩ | ⟨a, r0, m⟩
  · exact .inl ⟨a, r0, by rw [m]; rfl⟩
  · exact .inr ⟨a, r0, by rw [m]; rfl⟩

/-! ## The run on the runtime model -/

/-- **The compiled program, run by `Svm`.** `Svm.run` of the program
    `Svm.Elf.load` makes of the compiled ELF, under any syscall handler, from
    the state `Svm.Program.initState` builds with the ELF's read-only image, a
    zero 256 KiB stack, a zero heap of at least 32 KiB and one input region
    holding `b`, exits with the environment untouched after `N ≤ B` units: with
    r0 = 0 and the region holding `credited b` when `Accepts b`, otherwise with
    a nonzero r0 and the region holding `b`.

    `h`, `hB`: the emitter; `rc`: `certifyRuntime`; `hcu`, `budget`, `hheap`,
    `hheap'`: the invocation's meter and heap; the region hypotheses (one
    writable region at offset 0 holding `b`, within its reserved space, under
    4 GiB, at least 31216 bytes): the serializer, as `weth_input` shows for
    this program's instruction. -/
theorem weth_runs_on_svm {f : Svm.FeatureSet} {out : CompiledElf} (rc : RuntimeCertificate f out.elf)
    (h : compileToElf wethTransferLcnf = .ok out) {B : Nat} (hB : stepBound out.prog = some B)
    {σ : Type} (hd : Svm.SyscallHandler σ) (env : σ) (cu : Nat) (hcu : cu < 2 ^ 63)
    (budget : B ≤ cu) (heapSize : Nat) (hheap : 32768 ≤ heapSize) (hheap' : heapSize ≤ 2 ^ 32)
    (r : Svm.InputRegion) (b : ByteArray) (hv0 : r.vaddrOffset = 0) (hdata : r.data = b)
    (hwr : r.writable = true) (hres : b.size ≤ r.addressSpaceReserved) (hsz : 31216 ≤ b.size)
    (hb : b.size < 2 ^ 32) (r2 : UInt64) (resize : Int) :
    ∃ (sv' : Svm.VmState) (N : Nat),
      Svm.run (rc.loaded.toProgram f) hd
          ((rc.loaded.toProgram f).initState cu
            { rodata := rc.loaded.image.extract 0 rc.loaded.rodataSz,
              stack := Svm.Bytes.zeros Svm.stackMax, heap := Svm.Bytes.zeros heapSize,
              input := #[r], resizeDelta := resize } r2) env = .exit sv' env ∧
        N ≤ B ∧ sv'.cu = cu - N ∧ ∃ r', sv'.mem.input = #[r'] ∧
        ((Accepts b ∧ sv'.getReg 0 = 0 ∧ r'.data = credited b) ∨
          (¬ Accepts b ∧ sv'.getReg 0 ≠ 0 ∧ r'.data = b)) := by
  obtain ⟨o, N, run, hN, left, post⟩ := weth_run rc h hB b hsz cu hcu budget r2
  obtain ⟨sv', hrun, hs'⟩ := runRefinesWithoutSyscalls rc.prog _ hd _ _ o _ env rc.progRel
    (start_rel rc cu hcu heapSize hheap hheap' r b hv0 hdata hwr hres hb r2 resize) run
  obtain ⟨r', hin, -, hdat, -⟩ := hs'.mem.input
  have r0 : sv'.getReg 0 = o.getReg 0 := (hs'.reg 0 (by decide)).symm
  refine ⟨sv', N, hrun, hN, cu_after hcu (by omega) hs'.cuSmall left hs'.cu, r', hin, ?_⟩
  rw [r0, hdat]
  exact post

end SolanaLift.Compile.Weth
