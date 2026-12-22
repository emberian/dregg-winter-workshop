-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Cpi.Layout
import SolanaLift.Cpi.Stays
import SolanaLift.SbpfZkExec.Step
import SolanaLift.Refine.Run

/-!
# A caller's run with its invocations joined

`runRec_refines`: a run of the word machine over a tape of call records, each accepted by `join` for the
context the invocations before it left, is a completed `Svm.run` of the caller under the runtime's own
syscall handler. The invocations' callees are answered by executors that agree with the runtime's
(`Sim.Answers`); every other syscall is a hypothesis on the handler (`BaseRel`).
-/

namespace SolanaLift.Cpi
open PanZk.Zkvm Trjitt Svm Svm.Sys
open SolanaLift.SbpfZkExec (StRel CfgOk ProgOk SysRel insn)

set_option autoImplicit false

/-! ## Runs -/

/-- The handlers on every syscall that is not an invocation, at the stack height `height` and with the
input laid out as `L`'s: where trjitt's continues, the runtime's completes with the context as it was and
the memory's layout kept. -/
def BaseRel (L : Memory) (height : Nat) (p : Program) (tsys : Sbpf.SyscallHandler) (h : SyscallHandler InvokeCtx) : Prop :=
  ∀ (key : UInt32) (j : Sbpf.VmState) (S : Svm.VmState) (env : InvokeCtx), abiOf key.toBitVec = none →
    Refine.StateRel p j S → env.txn.stackHeight = height → S.mem.input.map meta_ = L.input.map meta_ →
    match tsys key j with
    | .cont j' => ∃ S', h key S env = .exit S' env ∧
        Refine.StateRel p j' { S' with cu := min S'.cu S.cu } ∧ Shape S'.mem S.mem
    | .halt .ok _ => False
    | .halt _ _ => True

section
variable {cfg : SbpfWordSem.Cfg} {code : SbpfWordSem.Word → SbpfWordSem.Word} {ro : SbpfWordSem.Bytes}
  {base : SbpfWordSem.Sys} {prog : Sbpf.VerifiedProgram} {tsys : Sbpf.SyscallHandler} {p : Program}
  {f : FeatureSet} {invoke : Invoker}

theorem cu_of {s : SbpfWordSem.St} {j : Sbpf.VmState} {S : Svm.VmState} (h : StRel cfg ro s j)
    (h' : Refine.StateRel p j S) : S.cu = cfg.budget.toNat - s.cu.toNat := by
  have e1 := h.cu
  have e2 := h'.cu_toInt
  have := h.cu_le
  omega

/-- A step at an instruction that is no invocation is a step under `base`. -/
theorem step_base {s : SbpfWordSem.St} {r : Option SbpfWordSem.CallRecord}
    (h : SbpfWordSem.atRecorded cfg code isInvoke s = false) :
    SbpfWordSem.step cfg code ro (SbpfWordSem.tapeSys cfg ro isInvoke base r) s =
      SbpfWordSem.step cfg code ro base s := by
  unfold SbpfWordSem.atRecorded at h
  unfold SbpfWordSem.step
  split
  · cases hd : SbpfWordSem.decode cfg.ver cfg.numSlots s.pc (code s.pc) (code (s.pc + 1#64)) with
    | none => rfl
    | some i =>
      rw [hd] at h
      cases i <;> try rfl
      simp only [Option.bind_some, SbpfWordSem.exec, SbpfWordSem.tapeSys]
      dsimp only at h
      rw [h]; rfl
  · rfl

theorem recorded_spec {s : SbpfWordSem.St} (h : SbpfWordSem.atRecorded cfg code isInvoke s = true) :
    ∃ k, SbpfWordSem.decode cfg.ver cfg.numSlots s.pc (code s.pc) (code (s.pc + 1#64)) =
      some (.callSyscall k) ∧ isInvoke k = true := by
  unfold SbpfWordSem.atRecorded at h
  split at h
  · exact ⟨_, ‹_›, h⟩
  · cases h

/-- Where the word machine is at no invocation, neither is trjitt's. -/
theorem plain_of (hprog : ProgOk cfg code prog) (hcfg : SbpfZkExec.CfgRel cfg prog) {s : SbpfWordSem.St}
    {j : Sbpf.VmState} (h1 : StRel cfg ro s j) (hat : SbpfWordSem.atRecorded cfg code isInvoke s = false)
    {out : SbpfWordSem.Out} (hst : SbpfWordSem.step cfg code ro base s = some out) :
    ∀ key, Refine.AtSyscall prog j key → abiOf key.toBitVec = none := by
  intro key hk
  obtain ⟨-, hpc, i, hdec, -⟩ := SbpfZkExec.step_cases hst
  have e := hprog.decode s.pc i (by rw [hcfg.numSlots]; exact hpc) hdec
  unfold Refine.AtSyscall at hk
  rw [h1.pc] at hk
  rw [Refine.getElem!_of_getElem? hk] at e
  simp only [Option.some.injEq] at e
  cases i <;> simp only [insn, reduceCtorEq] at e
  rename_i k
  cases e
  unfold SbpfWordSem.atRecorded at hat
  rw [hdec] at hat
  simpa [isInvoke] using hat

/-- A run that goes on finds an instruction. -/
theorem next_some (hprog : ProgOk cfg code prog) (hcfg : SbpfZkExec.CfgRel cfg prog) {s s' : SbpfWordSem.St}
    {rec : BitVec 32 → Bool} : ∀ {n : Nat} {tape : List SbpfWordSem.CallRecord},
    SbpfWordSem.runRec cfg code ro rec base n s tape = some s' → (prog.insns[s.pc.toNat]!).isSome
  | 0, _, h => by cases h
  | n + 1, tape, h => by
    unfold SbpfWordSem.runRec at h
    cases h2 : SbpfWordSem.step cfg code ro (SbpfWordSem.tapeSys cfg ro rec base tape.head?) s with
    | none => rw [h2] at h; cases h
    | some o =>
      obtain ⟨_, hpc, i, hdec, _⟩ := SbpfZkExec.step_cases h2
      rw [hprog.decode s.pc i (by rw [hcfg.numSlots]; exact hpc) hdec]
      rfl

/-- One step of trjitt's machine away from invocations, as steps of the runtime's run. -/
theorem svm_step (hp : Refine.ProgRel prog p) (hv : p.vasAdjust = false) {L : Memory} {height : Nat}
    (hbase : BaseRel L height p tsys (syscallHandler f p.memCfg invoke)) (env : InvokeCtx) {j : Sbpf.VmState}
    {S : Svm.VmState} (h2 : Refine.StateRel p j S) (hh : env.txn.stackHeight = height)
    (hi : S.mem.input.map meta_ = L.input.map meta_)
    (plain : ∀ key, Refine.AtSyscall prog j key → abiOf key.toBitVec = none) :
    match Sbpf.stepInsn prog tsys j with
    | .cont j' => ∃ S', (∀ F, Svm.runFuel p (syscallHandler f p.memCfg invoke) (F + 1) S env =
        Svm.runFuel p (syscallHandler f p.memCfg invoke) F S' env) ∧ Refine.StateRel p j' S' ∧
        Shape S'.mem S.mem ∧ S'.cu < S.cu
    | .halt .ok j' => ∃ S', (∀ F, Svm.runFuel p (syscallHandler f p.memCfg invoke) (F + 1) S env = .exit S' env) ∧
        Refine.StateRel p j' S' ∧ Shape S'.mem S.mem
    | .halt _ _ => True := by
  by_cases hat : ∃ key, Refine.AtSyscall prog j key
  · obtain ⟨key, hat⟩ := hat
    by_cases h0 : S.cu = 0
    · have : j.cu ≤ 0 := h2.cu_le_zero.mpr h0
      simp [Sbpf.stepInsn, this]
    obtain ⟨S1, hst, hrel, -⟩ := Refine.syscallRefines prog p j S key hp h2 hat (by omega)
    have hcu1 := (Refine.step_cu hst).2 key S1 rfl
    have lay := step_layout p hv hst
    have hpos : ¬ j.cu ≤ 0 := fun h => h0 (h2.cu_le_zero.mp h)
    have hlt : ¬ j.pc ≥ prog.numSlots := by
      intro hge
      unfold Refine.AtSyscall at hat
      rw [Array.getElem?_eq_none (by rw [hp.size]; exact hge)] at hat
      cases hat
    have hb := hbase key _ S1 env (plain key hat) hrel hh (lay.input.trans hi)
    unfold Refine.AtSyscall at hat
    simp only [Sbpf.stepInsn, hpos, hlt, ite_false, Refine.getElem!_of_getElem? hat, Sbpf.Insn.slots]
    revert hb
    cases tsys key { j with cu := j.cu - 1, pc := j.pc + 1 } with
    | halt c x => intro hb; cases c <;> first | exact hb.elim | trivial
    | cont x =>
      rintro ⟨S2, e, h3, h4⟩
      refine ⟨_, fun F => ?_, h3, h4.trans lay, ?_⟩
      · rw [Refine.runFuel_succ, hst]
        simp only [e]
      · show min S2.cu S1.cu < S.cu
        omega
  · have hns : ∀ key, ¬ Refine.AtSyscall prog j key := fun key h => hat ⟨key, h⟩
    have hag := Refine.step_agrees prog p tsys j S hp h2 hns
    revert hag
    cases Sbpf.stepInsn prog tsys j with
    | cont x =>
      rintro ⟨S1, hst, hrel, -⟩
      exact ⟨S1, fun F => by rw [Refine.runFuel_succ, hst], hrel, step_layout p hv hst,
        by have := (Refine.step_cu hst).1 S1 rfl; omega⟩
    | halt c x =>
      intro hag
      cases c <;> try trivial
      obtain ⟨S1, hst, hrel, -⟩ := hag
      exact ⟨S1, fun F => by rw [Refine.runFuel_succ, hst], hrel, step_layout p hv hst⟩

/-- **A caller's run over a tape of joined invocations is a run of the runtime.** -/
theorem runRec_go (hb : Between cfg prog.cfg p.memCfg) (hcfg : SbpfZkExec.CfgRel cfg prog)
    (hprog : ProgOk cfg code prog) (hp : Refine.ProgRel prog p) (hv : p.vasAdjust = false)
    (hsys : SysRel cfg ro base tsys) {L : Memory} {height : Nat}
    (hbase : BaseRel L height p tsys (syscallHandler f p.memCfg invoke)) : ∀ (n : Nat) (s s' : SbpfWordSem.St) (j : Sbpf.VmState) (S : Svm.VmState)
    (tape : List (SbpfWordSem.CallRecord × Invoker)) (env env' : InvokeCtx) (F : Nat),
    StRel cfg ro s j → Refine.StateRel p j S →
    Shape { L with resizeDelta := env.txn.resizeDelta } S.mem →
    (∀ x ∈ tape, Sim.Answers x.2 invoke ∧ KeepsStack x.2) → env.txn.stackHeight = height →
    joins L p.memCfg cfg.budget.toNat env tape = some env' →
    S.cu + 1 ≤ F →
    SbpfWordSem.runRec cfg code ro isInvoke base n s (tape.map (·.1)) = some s' →
    ∃ S' j', Svm.runFuel p (syscallHandler f p.memCfg invoke) F S env = .exit S' env' ∧
      StRel cfg ro s' j' ∧ Refine.StateRel p j' S' ∧
      Shape { L with resizeDelta := env'.txn.resizeDelta } S'.mem := by
  intro n
  induction n with
  | zero => intro s s' j S tape env env' F _ _ _ _ _ _ _ h; cases h
  | succ n ih =>
    intro s s' j S tape env env' F h1 h2 hL hans hht hj hF h
    obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    unfold SbpfWordSem.runRec at h
    cases hat : SbpfWordSem.atRecorded cfg code isInvoke s with
    | false =>
      rw [step_base hat] at h
      cases hst : SbpfWordSem.step cfg code ro base s with
      | none => rw [hst] at h; cases h
      | some out =>
        rw [hst] at h
        have plain := plain_of hprog hcfg h1 hat hst
        have refs := SbpfZkExec.step_refines (st := j) hb.ok hcfg hprog hsys h1
        cases out with
        | exit s1 =>
          simp only [hat] at h
          cases tape with
          | cons x rest => cases h
          | nil =>
            cases h; cases hj
            obtain ⟨j', e, hr⟩ := refs.2 _ hst
            have k := svm_step hp hv hbase env h2 hht hL.input.symm plain
            rw [e] at k
            obtain ⟨S', k1, k2, k3⟩ := k
            exact ⟨S', j', k1 F, hr, k2, hL.trans k3.symm⟩
        | cont s1 =>
          have hnext : (prog.insns[s1.pc.toNat]!).isSome := next_some hprog hcfg h
          obtain ⟨j', e, hr⟩ := refs.1 _ hst hnext
          have k := svm_step hp hv hbase env h2 hht hL.input.symm plain
          rw [e] at k
          obtain ⟨S', k1, k2, k3, k4⟩ := k
          rw [k1 F]
          simp only [hat, Bool.false_eq_true, ite_false] at h
          exact ih s1 s' j' S' tape env env' F hr k2 (hL.trans k3.symm) hans hht hj (by omega) h
    | true =>
      obtain ⟨hh, hdec, hinv⟩ := recorded_spec hat
      cases tape with
      | nil =>
        have stuck : SbpfWordSem.step cfg code ro (SbpfWordSem.tapeSys cfg ro isInvoke base none) s = none := by
          unfold SbpfWordSem.step
          split
          · rw [hdec]
            simp [SbpfWordSem.exec, SbpfWordSem.tapeSys, hinv]
          · rfl
        simp only [List.map_nil, List.head?_nil, stuck] at h
        cases h
      | cons x rest =>
        obtain ⟨r, o⟩ := x
        unfold isInvoke at hinv
        obtain ⟨abi, habi⟩ := Option.isSome_iff_exists.mp hinv
        -- The word machine's step.
        cases hst : SbpfWordSem.step cfg code ro
            (SbpfWordSem.tapeSys cfg ro isInvoke base (((r, o) :: rest).map (·.1)).head?) s with
        | none => rw [hst] at h; cases h
        | some out =>
        rw [hst] at h
        obtain ⟨hcu, hpc, i, hdec', hex⟩ := SbpfZkExec.step_cases hst
        rw [hdec] at hdec'
        cases hdec'
        simp only [SbpfWordSem.exec, SbpfWordSem.tapeSys, isInvoke, hinv, ite_true, List.map_cons,
          List.head?_cons, Option.map_eq_some_iff] at hex
        obtain ⟨s2, hrec, rfl⟩ := hex
        split at hrec
        case isFalse => cases hrec
        rename_i hhash
        subst hhash
        simp only [hat, ite_true, List.map_cons, List.tail_cons] at h
        -- The runtime's step to the syscall.
        have e := hprog.decode s.pc _ (by rw [hcfg.numSlots]; exact hpc) hdec
        have at_ : Refine.AtSyscall prog j (UInt32.ofBitVec r.hash) := by
          unfold Refine.AtSyscall
          have hi : j.pc < prog.insns.size := by rw [hp.size, hcfg.numSlots, h1.pc]; exact hpc
          rw [← h1.pc, getElem!_pos prog.insns j.pc hi] at e
          rw [Array.getElem?_eq_getElem hi, e]; rfl
        have pos : 0 < S.cu := by
          have := cu_of h1 h2
          have hlt : s.cu.toNat < cfg.budget.toNat := hcu
          omega
        obtain ⟨S1, hsvm, hrel, -⟩ := Refine.syscallRefines prog p j S _ hp h2 at_ pos
        have hcu1 := (Refine.step_cu hsvm).2 _ S1 rfl
        have lay : Shape S1.mem S.mem := step_layout p hv hsvm
        have pc1 : j.pc + 1 = (s.pc + 1#64).toNat := by
          have hlt : s.pc.toNat < cfg.numSlots.toNat := hpc
          have := hb.ok.numSlots
          rw [h1.pc, BitVec.toNat_add]; simp; omega
        have hs1 := (h1.tick hb.ok hcu).setPc pc1
        -- The join.
        simp only [joins, habi, Option.bind_some, Option.bind_eq_some_iff] at hj
        obtain ⟨env1, hj1, hj2⟩ := hj
        have hspent : r.spent = s.cu + 1#64 := by
          unfold SbpfWordSem.recordSys at hrec
          split at hrec
          · rename_i hc; exact hc.2.1.symm
          · cases hrec
        have call : AtCall p.memCfg (callerAt L p.memCfg cfg.budget.toNat env r) S1 env :=
          ⟨rfl, rfl, by
            rw [cu_of hs1 hrel]
            show cfg.budget.toNat - r.spent.toNat = _
            rw [hspent], (fill_shape _ _ _).trans (hL.trans lay.symm)⟩
        obtain ⟨S2, j2, hrun, h3, h4, h5, h6, -, h8⟩ :=
          join_sound hb hs1 hrel call (hans (r, o) (List.mem_cons_self ..)).1 hj1 hrec
        have hh := handler_invoke (f := f) habi hrun
        have clamp : ({ S2 with cu := min S2.cu S1.cu } : Svm.VmState) = S2 := by
          rw [Nat.min_eq_left h5]
        have hL2 : Shape { L with resizeDelta := env1.txn.resizeDelta } S2.mem := by
          have a := hL.trans lay.symm
          have a' : Shape { L with resizeDelta := env1.txn.resizeDelta }
            { S1.mem with resizeDelta := env1.txn.resizeDelta } := ⟨a.rodata, a.stack, a.heap, a.input, rfl⟩
          exact a'.trans h6
        rw [Refine.runFuel_succ, hsvm]
        simp only [hh, clamp]
        exact ih s2 s' j2 S2 rest env1 env' F h3 h4 hL2 (fun x hx => hans x (List.mem_cons_of_mem _ hx))
          ((congrArg List.length (join_stack (hans (r, o) (List.mem_cons_self ..)).2 hj1)).trans hht) hj2
          (by omega) h

/-- **A caller's run with its invocations joined is `Svm.run`.** -/
theorem runRec_refines (hb : Between cfg prog.cfg p.memCfg) (hcfg : SbpfZkExec.CfgRel cfg prog)
    (hprog : ProgOk cfg code prog) (hp : Refine.ProgRel prog p) (hv : p.vasAdjust = false)
    (hsys : SysRel cfg ro base tsys) {L : Memory} {height : Nat}
    (hbase : BaseRel L height p tsys (syscallHandler f p.memCfg invoke))
    {s s' : SbpfWordSem.St} {j : Sbpf.VmState} {S : Svm.VmState} (h1 : StRel cfg ro s j)
    (h2 : Refine.StateRel p j S) {env env' : InvokeCtx} (resize : env.txn.resizeDelta = S.mem.resizeDelta)
    {tape : List (SbpfWordSem.CallRecord × Invoker)} (hans : ∀ x ∈ tape, Sim.Answers x.2 invoke ∧ KeepsStack x.2)
    (hh : env.txn.stackHeight = height) (hL : Shape L S.mem) (hj : joins L p.memCfg cfg.budget.toNat env tape = some env') {fuel : Nat}
    (h : SbpfWordSem.runRec cfg code ro isInvoke base fuel s (tape.map (·.1)) = some s') :
    ∃ S' j', Svm.run p (syscallHandler f p.memCfg invoke) S env = .exit S' env' ∧
      StRel cfg ro s' j' ∧ Refine.StateRel p j' S' ∧
      Shape { L with resizeDelta := env'.txn.resizeDelta } S'.mem :=
  runRec_go hb hcfg hprog hp hv hsys hbase fuel s s' j S tape env env' _ h1 h2
    { hL with resize := resize } hans hh hj (Nat.le_refl _) h

end

end SolanaLift.Cpi

#assert_std_axioms SolanaLift.Cpi.runRec_refines
