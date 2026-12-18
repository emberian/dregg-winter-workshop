import SolanaLift.Path.Bridge
import Trjitt.Decompile.SymPlan

/-!
# A run cut into segment instances, to `Svm.bpfExecute`

trjitt's `Sym.plan_sound` says a chain of segment instances (`Sym.Inst`: a symbolic run of one
segment from its own entry state under its own environment), each run with its conditions holding
and each linked to the next (`Sym.Linked`: the next instance's entry holds the values this one
stopped with, which the receiver checks by the instances' link words), is a halting run of
trjitt's machine from any state related to the first instance's entry. This file starts that
chain where the runtime starts a program:

* `run_plan_rel`: a plan whose first instance enters at `runSt` on the space's environment runs
  from the runtime's entry machine `spaceVm` (`run_entry_rel`) to a halt, related to the last
  instance's final state under the last instance's environment.
* `plan_exit_used`: the last instance's units are within the budget.
* `bpfExecute_of_liftPlan`: for the executor's context of lifted paths (`liftCtx`) and the
  handler they run under (`liftHandler`), `Svm.bpfExecute` of the instruction returns what the
  last instance's final state says: its register 0, its region bytes under its environment
  (`finalBytes`), and the units the plan charged. It is `bpfExecute_of_liftPath` with the single
  run replaced by the plan.
-/

namespace SolanaLift.Path
open Trjitt Trjitt.Sbpf Trjitt.MainnetBench SolanaLift.Refine Trjitt.Decompile.Sym

set_option autoImplicit false

/-- The last instance of a plan `I :: rest`. -/
abbrev planLast (I : Inst) (rest : List Inst) : Inst := (I :: rest).getLast (List.cons_ne_nil _ _)

/-! ## Instances as the receiver builds them

A run's plan and the segment census (`SegCensus`) build every instance with `Inst.ofRun` and
every entry after the first with `nextSt` / `nextEnv`, so each is an `Inst` of which `Inst.Ok`
holds (`Inst.ofRun_ok`) and each entry holds what the instance before it stopped with
(`same_next`). -/

instance Cond.holdsDec (ρ : Env) : (c : Cond) → Decidable (c.holds ρ)
  | .jcc w32 jc a b t => inferInstanceAs (Decidable (evalJcc w32 jc (a.eval ρ) (b.eval ρ) = t))
  | .call c => inferInstanceAs (Decidable (ρ.crypto.sha256 (c.msgBytes ρ) = c.digest ρ ∧
      c.curve.eval ρ = (if ρ.crypto.onCurve (c.digest ρ) then 1 else 0)))

/-- A condition, decided under `ρ`. -/
def condHolds (ρ : Env) (c : Cond) : Bool := decide (c.holds ρ)

theorem condHolds_holds {ρ : Env} {c : Cond} (h : condHolds ρ c = true) : c.holds ρ :=
  of_decide_eq_true h

/-- The instance of a segment's run from `σ` with the branch directions `hints`: `segRun`'s
outcome and conditions, under `ρ0` with the words of the run's call records (`withCalls`), when
every condition holds there. -/
def Inst.ofRun (cx : Ctx) (budget : Nat) (σ : St) (ρ0 : Env) (stop : Nat → Bool) (n : Nat)
    (hints : List Bool) : Except String Inst :=
  match segRun cx stop budget n σ hints with
  | .error e => .error e
  | .ok (out, _, conds) =>
    if conds.all (condHolds (withCalls cx.crypto ρ0 conds)) then
      .ok { σ, ρ := withCalls cx.crypto ρ0 conds, stop, n, hints, out, conds }
    else .error "a condition of the segment does not hold"

/-- **An instance `Inst.ofRun` gives ran, with its conditions holding.** -/
theorem Inst.ofRun_ok {cx : Ctx} {budget : Nat} {σ : St} {ρ0 : Env} {stop : Nat → Bool} {n : Nat}
    {hints : List Bool} {I : Inst} (h : Inst.ofRun cx budget σ ρ0 stop n hints = .ok I) :
    I.Ok cx budget := by
  unfold Inst.ofRun at h
  cases hr : segRun cx stop budget n σ hints with
  | error e => rw [hr] at h; cases h
  | ok r =>
    obtain ⟨out, h', conds⟩ := r
    rw [hr] at h
    dsimp only at h
    split at h
    · rename_i hc
      cases h
      exact ⟨⟨h', hr⟩, fun x hx => condHolds_holds (List.all_eq_true.1 hc x hx)⟩
    · cases h

/-- The entry of the instance after one that stopped in `t`: `absStC` of `t`, its link words
numbered after the sysvar words `pre`, taking the address values `gs`. -/
def nextSt (pre : List UInt64) (t : St) (gs : List UInt64) : St :=
  { absStC pre.length t with guesses := gs }

/-- The environment of that entry: the sysvar words `pre`, then the link words, each the value
`t` holds under `ρ` (`linkValsC`). -/
def nextEnv (pre : List UInt64) (ρ : Env) (t : St) : Env :=
  { ρ with vars := pre ++ linkValsC ρ t }

theorem _root_.Trjitt.Decompile.Sym.Same.withGuesses {cx : Ctx} {ρ ρ' : Env} {σ σ' : St} (h : Same cx ρ ρ' σ σ')
    (gs : List UInt64) : Same cx ρ ρ' σ { σ' with guesses := gs } :=
  ⟨h.pc, h.nsym, h.regs, h.nframes, h.frames, h.used, fun r hr j => by
    have := h.cells r hr j
    cases r <;> exact this⟩

/-- **The link between consecutive instances**: the entry `nextSt` under `nextEnv` holds what
`t` holds under `ρ`, so `Linked` holds of an instance that stopped in `t` and the next. -/
theorem same_next (cx : Ctx) (ρ : Env) (t : St) (pre gs : List UInt64) (hsz : t.regs.size = 11) :
    Same cx ρ (nextEnv pre ρ t) t (nextSt pre t gs) :=
  (absStC_same cx ρ t pre hsz).withGuesses gs

/-- A segment instance that reaches the outermost exit charged at most its budget. -/
theorem segRun_exit_used {cx : Ctx} {stop : Nat → Bool} {budget n : Nat} {σ : St}
    {hints h' : List Bool} {t : St} {cs : List Cond}
    (h : segRun cx stop budget n σ hints = .ok (.exit t, h', cs)) : t.used ≤ budget := by
  unfold segRun at h
  split at h
  · cases h
  · rename_i t0 _ _ _
    split at h
    · cases h; assumption
    · cases h
  · split at h
    · exact run_exit_used _ _ _ _ _ _ _ _ _ _ _ h
    · cases h

/-- **The last instance's units are within the budget**: it ends at the outermost exit
    (`Linked`) by a run within the budget (`Inst.Ok`). -/
theorem plan_exit_used {cx : Ctx} {budget : Nat} :
    ∀ (rest : List Inst) (I : Inst), Linked cx (I :: rest) → (∀ J ∈ I :: rest, J.Ok cx budget) →
      (planLast I rest).out.st.used ≤ budget
  | [], I, hl, hj => by
    obtain ⟨t, ht⟩ := hl
    obtain ⟨⟨h', hr⟩, _⟩ := hj I (List.mem_singleton_self _)
    rw [ht] at hr
    show I.out.st.used ≤ budget
    rw [ht]
    exact segRun_exit_used hr
  | J :: rest, I, hl, hj => by
    have := plan_exit_used rest J hl.2 (fun K hK => hj K (List.mem_cons_of_mem _ hK))
    simpa [planLast, List.getLast_cons] using this

/-- **A plan from the runtime's entry is a run.** The first instance enters at `runSt` on the
    environment of the space (`hI`, `hρ`); the instances ran with their conditions holding, are
    linked, and the last reaches the outermost exit (`hl`, `hj`). Then on every space of the
    shape (`hok`) holding the known bytes (`hknown`), with units covering the budget (`hbud`),
    trjitt's machine halts successfully from `spaceVm`, related to the last instance's final
    state under the last instance's environment.

    Who discharges the hypotheses: `slots`, the program certificate; `hsys`, the handler (for
    `liftHandler`, `sysOk_lift`); `hl`, `hj`'s runs, computations (the receiver expands the
    plan); `hj`'s conditions and the link words `hl` equates, the instances' circuits and the
    plan's wiring; `hj`'s sysvar relation, the receiver's (each instance's sysvar words are the
    bank's, `svRel_slot`); `hok`, `hknown`, `hbud`, as for `run_path_rel`. -/
theorem run_plan_rel {image : LoadedElf} {prog : VerifiedProgram} {sys : SyscallHandler}
    (slots : prog.insns.size = prog.numSlots) {sv : Trjitt.SvmSyscalls.SysvarTable}
    {ks : List UInt32} (hsys : SysOkOn ks prog.cfg sv 1 {} sys) {sh : RunShape}
    {known : List (Nat × UInt8)} {svs : List SvShape} {gs : List UInt64} {budget : Nat}
    {I : Inst} {rest : List Inst} (hI : I.σ = runSt prog sh gs)
    {space : ByteArray} {vars : List UInt64} (hρ : I.ρ = spaceEnv prog space vars)
    (hl : Linked (runCtx image prog sh known svs ks) (I :: rest))
    (hj : ∀ J ∈ I :: rest, J.Ok (runCtx image prog sh known svs ks) budget ∧
      J.ρ.ver = prog.version ∧ SvRel (runCtx image prog sh known svs ks) J.ρ sv ∧ J.ρ.crypto = {})
    (cu : Int64) (hok : sh.ok space.size = true)
    (hknown : ∀ j v, lookup known j = some v → space.get! j = v) (hbud : (budget : Int) ≤ cu.toInt) :
    ∃ out k, (∀ F, runFuel prog sys (k + F) (spaceVm image prog sh space cu) = .halt .ok out) ∧
      Rel (runCtx image prog sh known svs ks) (planLast I rest).ρ cu.toInt (planLast I rest).out.st
        out := by
  have hR : Rel (runCtx image prog sh known svs ks) I.ρ cu.toInt I.σ (spaceVm image prog sh space cu) := by
    rw [hI, hρ]
    exact run_entry_rel image prog gs cu hok (ok_nonempty hok) hknown
  obtain ⟨out, rel, k, hk⟩ := plan_sound (runCtx_agrees image prog sh known slots svs ks) hsys hbud
    rest I _ hl hj hR
  exact ⟨out, k, hk, rel⟩

/-- `run_plan_rel` for `liftCtx` under `liftHandler` of a bank's feature set `f` and sysvar
    cache `sv`. -/
theorem lift_plan_rel {image : LoadedElf} {prog : VerifiedProgram}
    (slots : prog.insns.size = prog.numSlots) (f : Svm.FeatureSet) (sv : Svm.SysvarCache)
    {sh : RunShape} {known : List (Nat × UInt8)} {gs : List UInt64} {budget : Nat}
    {I : Inst} {rest : List Inst} (hI : I.σ = runSt prog sh gs)
    {space : ByteArray} {vars : List UInt64} (hρ : I.ρ = spaceEnv prog space vars)
    (hl : Linked (liftCtx image prog sh known) (I :: rest))
    (hj : ∀ J ∈ I :: rest, J.Ok (liftCtx image prog sh known) budget ∧ J.ρ.ver = prog.version ∧
      SvRel (liftCtx image prog sh known) J.ρ (tableOf sv) ∧ J.ρ.crypto = {})
    (cu : Int64) (hok : sh.ok space.size = true)
    (hknown : ∀ j v, lookup known j = some v → space.get! j = v) (hbud : (budget : Int) ≤ cu.toInt) :
    ∃ out k, (∀ F, runFuel prog (liftHandler (svmCfg prog f sv)) (k + F)
        (spaceVm image prog sh space cu) = .halt .ok out) ∧
      Rel (liftCtx image prog sh known) (planLast I rest).ρ cu.toInt (planLast I rest).out.st out :=
  run_plan_rel slots (sysOk_lift (svmCfg prog f sv) rfl) hI hρ hl hj cu hok hknown hbud

set_option maxHeartbeats 1000000 in
/-- **A plan of segment instances is `Svm.bpfExecute` of the instruction.** For a certified
    program and a plan of the executor's runs under `liftCtx` (`hI`, `hρ`, `hl`, `hj` as in
    `run_plan_rel`) on the runtime's serialized regions of the instruction: `Svm.bpfExecute`
    returns what the last instance's final state gives, its register 0 and its region bytes
    evaluated under the last instance's environment, with the heap cost and the plan's units
    charged.

    Who discharges the hypotheses: `rc`, `certifyRuntime`; `slots`, the program certificate;
    `hl`, `hj`, as in `run_plan_rel`; `ok`, `lay`, `hsh`, `hspace`, `hok`, `hregs`, `hstack`,
    `hheap`, computations on the instruction and its serialized regions; `hknown`, the shape's
    known bytes against the space; `hco`, `Svm.SlotBank.sysvars_coherent`; `hgs`, the bank's
    feature set; `hcu`, `heapMax`, `hbud`, the invocation. -/
theorem bpfExecute_of_liftPlan (invoke : Svm.Invoker) (env : Svm.ExecEnv) {elf : ByteArray}
    (rc : RuntimeCertificate env.features elf) (slots : rc.prog.insns.size = rc.prog.numSlots)
    {sh : RunShape} {known : List (Nat × UInt8)} {gs : List UInt64} {budget : Nat}
    {I : Inst} {rest : List Inst} (hI : I.σ = runSt rc.prog sh gs)
    {space : ByteArray} {vars : List UInt64} (hρ : I.ρ = spaceEnv rc.prog space vars)
    (hl : Linked (liftCtx rc.image rc.prog sh known) (I :: rest))
    (hj : ∀ J ∈ I :: rest, J.Ok (liftCtx rc.image rc.prog sh known) budget ∧
      J.ρ.ver = rc.prog.version ∧ SvRel (liftCtx rc.image rc.prog sh known) J.ρ (tableOf env.sysvars) ∧
      J.ρ.crypto = {})
    {t : Svm.TxnCtx} {instr : Svm.InstrInfo} {sr : Svm.Serialized}
    (ok : Svm.serializeParameters (Svm.SerializeCfg.ofFeatures env.features) t instr false = .ok sr)
    (lay : Laid (sr.inputRegions t instr))
    (hsh : sh.regions = (sr.inputRegions t instr).map regionShape)
    (hspace : SpaceHolds space (sr.inputRegions t instr)) (hok : sh.ok space.size = true)
    (hregs : sh.regs = entryRegs (UInt64.ofNat
      (if env.features.active .provide_instruction_data_offset_in_vm_r2 then sr.instrDataAddr else 0)))
    (hstack : sh.stack ≤ Svm.stackMax) (hheap : sh.heap ≤ env.heapSize)
    (hknown : ∀ j v, Decompile.Sym.lookup known j = some v → space.get! j = v)
    (hco : env.sysvars.Coherent) (hgs : env.features.active .get_sysvar_syscall_enabled = true)
    (cu : Nat) (hcu : cu < 2 ^ 63) (heapMax : env.heapSize ≤ Svm.heapMax)
    (hbud : Svm.heapCost env.heapSize + budget ≤ cu) :
    Svm.bpfExecute invoke env t instr cu ⟨rc.loaded, rc.loaded.toProgram env.features⟩ false =
      spaceReturn (.ofFeatures env.features) sr t instr (sr.inputRegions t instr)
        (fun i => finalBytes (liftCtx rc.image rc.prog sh known) (planLast I rest).out.st
          (planLast I rest).ρ (sh.regions[i]!).size i)
        (((planLast I rest).out.st.regs[0]!).eval (planLast I rest).ρ)
        (cu - Svm.heapCost env.heapSize - (planLast I rest).out.st.used) := by
  have hused := plan_exit_used rest I hl (fun J hJ => (hj J hJ).1)
  have hc0 : (Int64.ofInt ((cu - Svm.heapCost env.heapSize : Nat) : Int)).toInt =
      ((cu - Svm.heapCost env.heapSize : Nat) : Int) := by
    rw [Int64.toInt_ofInt, Int.bmod_eq_of_le (by simp [Int64.size]) (by simp [Int64.size]; omega)]
  obtain ⟨out, k, hk, rel⟩ := lift_plan_rel slots env.features env.sysvars hI hρ hl hj
    (Int64.ofInt ((cu - Svm.heapCost env.heapSize : Nat) : Int)) hok hknown (by rw [hc0]; omega)
  have hsz : sh.regions.size = (sr.inputRegions t instr).size := by rw [hsh, Array.size_map]
  refine bpfExecute_of_space invoke env rc (keyRel_lift rc.progRel.cfgRel rfl env.features hgs invoke)
    (fun c hf hs hd => sysvarCtx_svm rc.prog hco hf hs hd) ok lay hsh hspace hregs hstack
    hheap cu (planLast I rest).out.st.used hcu heapMax (by omega) _ _
    ⟨out, k + 0, hk 0, rel.regs 0 (by omega), cu_sub (by omega) (by omega) (by rw [rel.cu, hc0]), ?_,
      fun i hi => ?_⟩
  · rw [rel.next, ← hsz]
    have := ok_nonempty hok
    simp [liftCtx, runCtx, RunShape.rest]; omega
  · obtain ⟨hd, hw⟩ := inputAt_final rel hok (hsz ▸ hi)
    refine ⟨by rw [hd, getElem!_pos _ _ (hsz ▸ hi)], ?_⟩
    rw [hw]
    simp only [hsh, Array.getElem_map, regionShape]

end SolanaLift.Path
