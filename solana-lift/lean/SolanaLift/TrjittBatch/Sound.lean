-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.TrjittBatch.Receiver

namespace SolanaLift.TrjittBatch
open Cfg Cfg.Receiver
open Trjitt Trjitt.Ir Trjitt.Sbpf Trjitt.Backend
set_option autoImplicit false
variable {n : Nat} {xs : Fin n → Invocation}

/-- Every index, including repetitions. The exact tape counts repeated
calls separately. Execution carries the uniqueness of the reconstructed
path, its before image, the chronological RAM tape and the installed
handler's answer for every record. -/
theorem trjittBatch_refines_svm (sat : TrjittSlabBatch xs) (i : Fin n) :
    let x := xs i
    let j := x.job
    let w := x.data
    ∃ path z, Execution j x.key w x.cuts path z ∧
      Svm.bpfExecute j.invoke j.env j.txn j.ix j.cu j.ready false =
        Svm.bpfReturn (.ofFeatures j.env.features) j.sr z.ctx.txn j.ix false z.observe ∧
      Image w false j.start.mem ∧ Image w true z.observe.mem ∧
      w.initialR2 = j.start.getReg 2 ∧ z.observe.getReg 0 = w.exitCode ∧
      j.execute.cu + w.used.toNat = w.budget.toNat ∧
      path.flatMap (fun a => a.calls w) = w.calls.toList ∧
      invocations (path.flatMap (fun a => a.calls w)) = invocations w.calls.toList := by
  have a := accepted sat i
  obtain ⟨path,z,e⟩ := a.trace
  exact ⟨path,z,e,e.result,e.before,e.ended.accounts,a.runtime.arg,e.ended.code,
    e.meter,e.exactTape,congrArg invocations e.exactTape⟩

/-- The gate obligation is on the actual SLBC bytes and actual lane
words, even when the permutation places the lane out of order. -/
theorem opened_equations (sat : TrjittSlabBatch xs) (i : Fin n)
    {a : Visit} (ha : a ∈ visits (xs i).key (xs i).data) : a.Equations := by
  obtain ⟨path,z,e⟩ := (accepted sat i).trace
  exact (e.issued a (e.ordered.mem_iff.mp ha)).1

#tooth changed_instruction :
    ∀ {m : Nat} {ys : Fin m → Invocation} (i : Fin m) (a : Visit) (pc inst : UInt64),
      a ∈ visits (ys i).key (ys i).data → (pc,inst) ∈ a.text →
      (ys i).key.text[pc.toNat]? ≠ some inst → ¬TrjittSlabBatch ys := by
  intro m ys i a pc inst ha fetched bad sat
  exact bad (((accepted sat i).rows a ha).1.code (pc,inst) fetched)

#tooth readonly_store :
    ∀ {m : Nat} {ys : Fin m → Invocation} (i : Fin m) (a : Visit) (r : Port),
      a ∈ visits (ys i).key (ys i).data → r ∈ a.enabled a.region.access →
      field r 3 = 1 →
      (((ys i).cuts (stamp a.src)).observe.mem.translate (ys i).job.program.memCfg
        (field r 1) (field r 2).toNat true).isSome = false →
      ¬TrjittSlabBatch ys := by
  intro m ys i a r ha access wr denied sat
  have ok := (((accepted sat i).rows a ha).2.ranges r access).2.2
  simp [wr,denied] at ok

#assert_std_axioms opened_equations changed_instruction readonly_store

/-- Parameterizing the simulation by a verified packed pass lets the
same proof cover the full optimizer and the identity pass. -/
def fused (pass : VerifiedPackedPass packedSemantics.runFuel) (p : VerifiedProgram) (im : LoadedElf) :=
  pass.run (liftVerifiedProgramWithRaw p im.text)

/-- This direction is needed by a prover. Only observable fields agree.
A register eliminated by DCE need not agree at exit. -/
theorem optimized_refines_runFuel (pass : VerifiedPackedPass packedSemantics.runFuel) {p : VerifiedProgram} {im : LoadedElf}
    {sys : SyscallHandler} {fuel : Nat} {a z : VmState}
    (verify : verifyProgramWithConfig im.version im.text im.entryPc (AgaveConfig.forElf im true) = .ok p)
    (small : im.text.size / 8 + 1 < 2^32) (hSys : SyscallPcWf sys)
    (entry : EntryState (liftVerifiedProgramWithRaw p im.text) a)
    (rows : Steps (fused pass p im) sys fuel {vm := a} z) :
    ∃ out, Sbpf.runFuel p sys fuel a = .halt .ok out ∧ z.mem = out.mem ∧
      z.getReg 0 = out.getReg 0 ∧ z.cu = out.cu := by
  have opt := pass.sound _ sys hSys fuel _ entry
  have hot : packedSemantics.runFuel (fused pass p im) sys fuel a = .halt .ok z := rows.run
  unfold fused at hot
  rw [hot,verifyProgramWithConfig_liftWithRaw_eq_sbpf _ _ _ _ _ verify small] at opt
  revert opt
  cases Sbpf.runFuel p sys fuel a with
  | cont _ => exact fun h => False.elim h
  | halt c v =>
    rintro ⟨rfl,_,cu,_,mem,reg⟩
    exact ⟨v,rfl,mem,reg rfl,cu⟩

/-- Connect an opened packed trace to the very same runtime exit.
The handler relation and the initial representation are explicit. -/
theorem fused_and_mapped (pass : VerifiedPackedPass packedSemantics.runFuel)
    (sat : TrjittSlabBatch xs) (i : Fin n)
    {p : VerifiedProgram} {im : LoadedElf} {sys : SyscallHandler}
    {fuel : Nat} {a z : VmState} {I : Svm.InvokeCtx → Prop}
    (_parsed : parseElf (xs i).key.elf = .ok im)
    (verify : verifyProgramWithConfig im.version im.text im.entryPc (AgaveConfig.forElf im true) = .ok p)
    (small : im.text.size / 8 + 1 < 2^32) (hSys : SyscallPcWf sys)
    (entry : EntryState (liftVerifiedProgramWithRaw p im.text) a)
    (pr : Refine.ProgRel p (xs i).job.program)
    (hr : Refine.HandlerRel (xs i).job.program I sys (xs i).job.handler)
    (sr : Refine.StateRel (xs i).job.program a (xs i).job.start)
    (init : I (xs i).job.context)
    (rows : Steps (fused pass p im) sys fuel {vm := a} z) :
    let x := xs i
    ∃ out path stop, Sbpf.runFuel p sys fuel a = .halt .ok out ∧
      Execution x.job x.key x.data x.cuts path stop ∧
      Refine.StateRel x.job.program out stop.observe ∧
      z.mem = out.mem ∧ z.getReg 0 = out.getReg 0 ∧ z.cu = out.cu := by
  obtain ⟨out,run,mem,reg,cu⟩ := optimized_refines_runFuel pass verify small hSys entry rows
  obtain ⟨sv,ctx,eq,_,rel,_⟩ := Refine.runRefines p _ I sys _ fuel a out _ _ pr hr sr init run
  obtain ⟨path,stop,e⟩ := (accepted sat i).trace
  have same : sv = stop.observe := congrArg Svm.Outcome.vm (eq.symm.trans e.run)
  exact ⟨out,path,stop,run,e,same ▸ rel,mem,reg,cu⟩

#assert_std_axioms trjittBatch_refines_svm optimized_refines_runFuel fused_and_mapped
end SolanaLift.TrjittBatch
