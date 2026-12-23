-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Asm.Prod
import SolanaLift.Asm.TableCheck
import SolanaLift.Asm.Run
import SolanaLift.Refine.Run

/-!
# The product on the machine, and in the runtime's interpreter

* `mul_runs`, `cook_runs`, `prod_runs`: trjitt's machine, standing at a call of one of the three functions in any
  program that has them, comes back with what `mul_exec`, `cook_exec` and `prod_exec` say, in so many steps and units.
* `build`: the program of `SolanaLift.Asm.Tower` with its tables, written only when the tables pass `tablesCheck`.
  `build_is`: what was written is that program, and its tables satisfy `TablesOk` in a machine that has them.
* `Exec.svm`: a run of an assembled program from its entry is a completed `Svm.run`, by
  `SolanaLift.Refine.runRefinesWithoutSyscalls`; `product_svm` is that for the program whose entry is `prod`.
-/

namespace SolanaLift.Asm
open Trjitt Trjitt.Sbpf Dsig.BinField Dsig.Piop

set_option autoImplicit false

/-- The machine's registers and memory as a state. -/
def stOf (vm : VmState) : St := ⟨fun r => vm.getReg r, memOf vm.mem⟩

/-- The machine is about to call function `f` of `fs`. -/
structure AtCall (prog : VerifiedProgram) (fs : List Code) (f : Nat) (vm : VmState) : Prop where
  regs : vm.regs.size = 11
  flat : Flat vm.mem
  insn : prog.insns[vm.pc]? = some (some (.callImm (start fs f)))

theorem AtCall.rel {prog : VerifiedProgram} {fs : List Code} {f : Nat} {vm : VmState} (A : AtCall prog fs f vm) :
    VRel vm (stOf vm) := ⟨A.regs, fun _ _ => rfl, A.flat, rfl⟩

/-- A call of a function, from where the machine stands, to where it comes back. -/
theorem call_runs {prog : VerifiedProgram} {fs : List Code} (P : Is prog fs) {f : Nat} {c : Code} (hf : fs[f]? = some c)
    {vm : VmState} (A : AtCall prog fs f vm) {t : St} {n d : Nat} (E : Exec fs d c (stOf vm).enter n t)
    (hc : (n + 2 : Int) ≤ vm.cu.toInt) (hd : vm.frames.size + d < 62) :
    ∃ vm', Ends prog vm (n + 2) ((stOf vm).leave t) (vm.pc + 1) vm' := by
  have X : Exec fs (d + 1) (.call f) (stOf vm) (n + 2) ((stOf vm).leave t) := .call hf E
  exact X.run P rfl A.rel (fun i hi => by
    have : i = 0 := by simpa [Code.emit] using hi
    subst this
    exact A.insn) (by exact_mod_cast hc) (by omega)

/-- **The product with a prepared factor, on the machine.** -/
theorem mul_runs {prog : VerifiedProgram} {fs : List Code} (P : Is prog fs) {f : Nat} (hf : fs[f]? = some Tower.mul)
    {vm : VmState} (A : AtCall prog fs f vm) (hc : 599 ≤ vm.cu.toInt) (hd : vm.frames.size < 62) {a0 a1 a2 : UInt64}
    (M : Tower.MulPre (stOf vm).enter a0 a1 a2) :
    ∃ n vm', n ≤ 599 ∧ Steps prog n vm vm' ∧ vm'.pc = vm.pc + 1 ∧ vm'.cu.toInt = vm.cu.toInt - n ∧
      vm'.frames = vm.frames ∧
      val3 (get64 (memOf vm'.mem).byte (vm.getReg r3)) (get64 (memOf vm'.mem).byte (vm.getReg r3 + 8))
          (get64 (memOf vm'.mem).byte (vm.getReg r3 + 16)) =
        CommRingOps.mul (val3 a0 a1 a2)
          (val3 (get64 (memOf vm.mem).byte (vm.getReg r2)) (get64 (memOf vm.mem).byte (vm.getReg r2 + 8))
            (get64 (memOf vm.mem).byte (vm.getReg r2 + 16))) := by
  obtain ⟨n, t, X, B, hv, -⟩ := Tower.mul_exec fs 0 (stOf vm).enter a0 a1 a2 M
  obtain ⟨vm', E⟩ := call_runs P hf A X (by omega) (by omega)
  refine ⟨n + 2, vm', by omega, E.steps, E.pc, E.cu, E.frames, ?_⟩
  rw [enter_reg _ r3 (by decide), enter_reg _ r2 (by decide), enter_mem] at hv
  rw [E.rel.mem, leave_mem]
  exact hv

/-- **Preparing a factor, on the machine.** -/
theorem cook_runs {prog : VerifiedProgram} {fs : List Code} (P : Is prog fs) {f : Nat} (hf : fs[f]? = some Tower.cook)
    {vm : VmState} (A : AtCall prog fs f vm) (hc : 183 ≤ vm.cu.toInt) (hd : vm.frames.size < 62)
    (C : Tower.CookPre (stOf vm).enter) :
    ∃ n vm', n ≤ 183 ∧ Steps prog n vm vm' ∧ vm'.pc = vm.pc + 1 ∧ vm'.cu.toInt = vm.cu.toInt - n ∧
      vm'.frames = vm.frames ∧
      Tower.Prepared (memOf vm'.mem).byte (vm.getReg r2) (get64 (memOf vm.mem).byte (vm.getReg r1))
        (get64 (memOf vm.mem).byte (vm.getReg r1 + 8)) (get64 (memOf vm.mem).byte (vm.getReg r1 + 16)) := by
  obtain ⟨n, t, X, B, hv, -⟩ := Tower.cook_exec fs 0 (stOf vm).enter C
  obtain ⟨vm', E⟩ := call_runs P hf A X (by omega) (by omega)
  refine ⟨n + 2, vm', by omega, E.steps, E.pc, E.cu, E.frames, ?_⟩
  rw [enter_reg _ r2 (by decide), enter_reg _ r1 (by decide), enter_mem] at hv
  rw [E.rel.mem, leave_mem]
  exact hv

/-- **The product, on the machine.** Standing at a call of `prod`, the machine comes back, in at most 789 steps and
as many units, with the three words at `r3` the product in `GF(2^192)` of the elements that were at `r1` and `r2`. -/
theorem prod_runs {prog : VerifiedProgram} {fs : List Code} (P : Is prog fs) {f cookFn mulFn : Nat}
    (hf : fs[f]? = some (Tower.prod cookFn mulFn)) (hk : fs[cookFn]? = some Tower.cook) (hm : fs[mulFn]? = some Tower.mul)
    {vm : VmState} (A : AtCall prog fs f vm) (hc : 789 ≤ vm.cu.toInt) (hd : vm.frames.size < 61)
    (Q : Tower.ProdPre (stOf vm).enter) :
    ∃ n vm', n ≤ 789 ∧ Steps prog n vm vm' ∧ vm'.pc = vm.pc + 1 ∧ vm'.cu.toInt = vm.cu.toInt - n ∧
      vm'.frames = vm.frames ∧
      val3 (get64 (memOf vm'.mem).byte (vm.getReg r3)) (get64 (memOf vm'.mem).byte (vm.getReg r3 + 8))
          (get64 (memOf vm'.mem).byte (vm.getReg r3 + 16)) =
        CommRingOps.mul
          (val3 (get64 (memOf vm.mem).byte (vm.getReg r1)) (get64 (memOf vm.mem).byte (vm.getReg r1 + 8))
            (get64 (memOf vm.mem).byte (vm.getReg r1 + 16)))
          (val3 (get64 (memOf vm.mem).byte (vm.getReg r2)) (get64 (memOf vm.mem).byte (vm.getReg r2 + 8))
            (get64 (memOf vm.mem).byte (vm.getReg r2 + 16))) := by
  obtain ⟨n, t, X, B, hv, -⟩ := Tower.prod_exec fs 0 cookFn mulFn hk hm (stOf vm).enter Q
  obtain ⟨vm', E⟩ := call_runs P hf A X (by omega) (by omega)
  refine ⟨n + 2, vm', by omega, E.steps, E.pc, E.cu, E.frames, ?_⟩
  rw [enter_reg _ r3 (by decide), enter_reg _ r2 (by decide), enter_reg _ r1 (by decide), enter_mem] at hv
  rw [E.rel.mem, leave_mem]
  exact hv

/-! ## The program that is written -/

theorem verify_cfg (ver : Version) (text : ByteArray) (entryPc : Nat) (cfg : AgaveConfig) (prog : VerifiedProgram)
    (h : verifyProgramWithConfig ver text entryPc cfg = .ok prog) : prog.cfg = cfg ∧ prog.version = ver := by
  dsimp only [verifyProgramWithConfig, bind, Except.bind, pure, Except.pure,
    throw, throwThe, MonadExceptOf.throw] at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  cases hdec : verifyDecodeLoopWithMode ver text (text.size / 8) 0
      (Array.replicate (text.size / 8) none) ver.staticSyscalls with
  | error e => rw [hdec] at h; cases h
  | ok insns =>
    rw [hdec] at h; dsimp only at h
    cases hmk : verifyMarkLeadersLoopWithMode (text.size / 8) insns ver.staticSyscalls (text.size / 8) 0
        (((Array.replicate (text.size / 8) false).set! 0 true).set! entryPc true) with
    | error e => rw [hmk] at h; cases h
    | ok leaders =>
      rw [hmk] at h; injection h with hp; subst hp; exact ⟨rfl, rfl⟩

/-- What `assemble` writes is the program it was given, with that read-only data. -/
theorem assemble_is {fs : List Code} {ro : ByteArray} {out : Assembled} (h : assemble fs ro = .ok out)
    (hok : fs.all Code.ok = true) : Is out.prog fs ∧ out.image.rodata.data = ro.data := by
  unfold assemble at h
  dsimp only at h
  split at h
  · cases h
  · rename_i image hi
    split at h
    · cases h
    · rename_i prog hp
      split at h
      · rename_i hc
        injection h with h
        subst h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, -⟩, h5⟩ := hc
        obtain ⟨hcfg, hver⟩ := verify_cfg _ _ _ _ _ hp
        have iv : image.version = .v3 := hver.symm.trans h3
        refine ⟨⟨h1, by rw [h2]; simp, h3, ?_, ?_, ?_, hok⟩, h5⟩
        · show prog.cfg.enableStackFrameGaps = false
          rw [hcfg]; simp [AgaveConfig.forElf, iv, Version.stackFrameGaps]
        · show prog.cfg.stackFrameSize = 4096
          rw [hcfg]; rfl
        · show prog.cfg.maxCallDepth = 64
          rw [hcfg]; rfl
      · cases h

namespace Tower

theorem functions_ok : functions.all Code.ok = true := by decide +kernel

/-- **What is written.** It is the program `functions`, and in a machine whose read-only data is `tables` the tables
are those the product needs. -/
theorem build_is {out : Assembled} (h : build = .ok out) :
    Is out.prog functions ∧ out.image.rodata.data = tables.data ∧
    ∀ g : GuestMem, Flat g → g.rodata.data = tables → TablesOk (memOf g).byte := by
  unfold build at h
  split at h
  · rename_i hc
    obtain ⟨hi, hr⟩ := assemble_is h functions_ok
    exact ⟨hi, hr, fun g F e => tablesOk_of_check hc F e⟩
  · cases h

end Tower

/-! ## In the runtime's interpreter -/

/-- **A run of an assembled program is a run of `Svm`.** Where the two loaders gave the same program and the two
machines start alike, what `Exec` says of the entry function is what `Svm.run` ends with: it exits, in a state that
trjitt's end state, which is `t`, is related to. -/
theorem Exec.svm {prog : VerifiedProgram} {fs : List Code} (P : Is prog fs) {d : Nat} {c : Code} {s t : St} {n : Nat}
    (hf : fs[0]? = some c) (E : Exec fs d c s n t) {vm : VmState} (R : VRel vm s) (hp : vm.pc = 0)
    (hfr : vm.frames = #[]) (hd : d < 63) (hc : (n + 1 : Int) ≤ vm.cu.toInt)
    {σ : Type} (p : Svm.Program) (h : Svm.SyscallHandler σ) (sv : Svm.VmState) (env : σ)
    (PR : Refine.ProgRel prog p) (SR : Refine.StateRel p vm sv) :
    ∃ sv' vm', Svm.run p h sv env = .exit sv' env ∧ Refine.StateRel p vm' sv' ∧ VRel vm' t := by
  obtain ⟨vm', hr, R', -⟩ := E.halts P hf R hp hfr hd hc
  obtain ⟨s', run, rel, -⟩ := Refine.runRefinesWithoutSyscalls prog p h (n + 1) vm vm' sv env PR SR hr
  exact ⟨s', vm', run, rel, R'⟩

/-- The program whose entry is the product. -/
def Tower.productProgram : List Code := [Tower.prod 1 2, Tower.cook, Tower.mul]

/-- **The product in the runtime's interpreter.** `Svm.run` of the product program exits, and the three words at
`r3`, in the memory of the machine its end state is related to, are the product in `GF(2^192)` of the elements that
were at `r1` and `r2`. -/
theorem product_svm {prog : VerifiedProgram} (P : Is prog Tower.productProgram) {vm : VmState} (hr : vm.regs.size = 11)
    (F : Flat vm.mem) (hp : vm.pc = 0) (hfr : vm.frames = #[]) (hc : 788 ≤ vm.cu.toInt) (Q : Tower.ProdPre (stOf vm))
    {σ : Type} (p : Svm.Program) (h : Svm.SyscallHandler σ) (sv : Svm.VmState) (env : σ)
    (PR : Refine.ProgRel prog p) (SR : Refine.StateRel p vm sv) :
    ∃ sv' vm', Svm.run p h sv env = .exit sv' env ∧ Refine.StateRel p vm' sv' ∧
      val3 (get64 (memOf vm'.mem).byte (vm.getReg r3)) (get64 (memOf vm'.mem).byte (vm.getReg r3 + 8))
          (get64 (memOf vm'.mem).byte (vm.getReg r3 + 16)) =
        CommRingOps.mul
          (val3 (get64 (memOf vm.mem).byte (vm.getReg r1)) (get64 (memOf vm.mem).byte (vm.getReg r1 + 8))
            (get64 (memOf vm.mem).byte (vm.getReg r1 + 16)))
          (val3 (get64 (memOf vm.mem).byte (vm.getReg r2)) (get64 (memOf vm.mem).byte (vm.getReg r2 + 8))
            (get64 (memOf vm.mem).byte (vm.getReg r2 + 16))) := by
  obtain ⟨n, t, X, B, hv, -⟩ := Tower.prod_exec Tower.productProgram 0 1 2 rfl rfl (stOf vm) Q
  obtain ⟨sv', vm', run, rel, R'⟩ := X.svm P rfl (⟨hr, fun _ _ => rfl, F, rfl⟩ : VRel vm (stOf vm)) hp hfr (by decide)
    (by omega) p h sv env PR SR
  refine ⟨sv', vm', run, rel, ?_⟩
  rw [R'.mem]
  exact hv

end SolanaLift.Asm
