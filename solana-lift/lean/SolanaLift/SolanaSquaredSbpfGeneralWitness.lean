-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SolanaSquaredSbpfGeneralRuntime
import SolanaLift.SolanaSquaredSbpfRuns

/-!
# Executable witnesses for the general runtime interface

One application uses the 2,470-slot deployed counter certified by
`solana-deployed-runs`. A second uses the kernel-certified four-slot v0 ELF
on a different input length with a three-byte instruction and no accounts.
Neither constructs a trace of the outer book.
-/

namespace SolanaLift.SolanaSquared.SbpfGeneral.Examples

open Svm Trjitt SolanaLift.Refine SolanaLift.SbpfZkExec SolanaLift.Cpi
open PanZk.Zkvm
open PanZk.Zkvm.SbpfChipletSound (HasWord)
open PanZk.Zkvm.SbpfSparseSound PanZk.Zkvm.SbpfSparseSound.CounterRun
open SolanaLift.SolanaSquared.SbpfEvidence (pubkeyOfDg)
open SolanaLift.SolanaSquared.SbpfEvidence.Witness

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

variable {elf : ByteArray} {rc : RuntimeCertificate env0.features elf}

def counter (h : SbpfFiles.IsCounter rc) : DeployedSparse env0 where
  key := counterProg0
  elf := elf
  rc := rc
  v0 := false
  version := h.version
  gaps := h.gaps
  code := counterCode
  code_eq := h.code
  code_lt := by rw [h.code, List.length_map, List.length_range, h.size]; decide
  entry := 553#64
  entry_eq := h.entry
  entry_lt := by rw [h.code, List.length_map, List.length_range, h.size]; decide
  ro := counterRo
  ro_lt := by rw [h.ro, List.length_map, List.length_range]; decide
  ro_size := by rw [h.ro, List.length_map, List.length_range]; exact h.rodata
  ro_bytes := by
    intro k hk
    simp [h.ro] at hk ⊢

def increment : Call := ⟨20761#64, counterRun.dict, [], 110#64⟩

theorem counter_statement (h : SbpfFiles.IsCounter rc) :
    (counter h).statement increment = counterRun := by
  have stack : (counter h).stackSize = 65536 := by
    unfold DeployedSparse.stackSize
    change (if !SbpfFiles.hasCalls rc then 4096 else if rc.image.version.stackFrameGaps
      then 131072 else 65536) = _
    rw [h.calls, h.version]
    rfl
  unfold DeployedSparse.statement
  rw [stack, show (counter h).rc.prog.cfg.textVaddr.toBitVec = _ from h.textVaddr]
  rfl

theorem counter_entry (h : SbpfFiles.IsCounter rc) :
    Entry (counter h) increment tCharged instr0 := by
  obtain ⟨sr, ok, input, regions, size, _, bytes⟩ := SbpfEvidence.CounterRuns.serialized
  obtain ⟨sr', ok', _, _, buf, _⟩ := serialize_legacy (SerializeCfg.ofFeatures env0.features)
    rfl tCharged instr0 (pubkeyOfDg counterProg0) (by decide) rfl witness_resolves
  rw [ok] at ok'
  cases ok'
  have eq : sr.buffer = (counter h).buffer tCharged instr0 := by
    rw [buf, show legacyTail (SerializeCfg.ofFeatures env0.features).directAccountPointers
      tCharged instr0 = ByteArray.empty from rfl, ByteArray.append_empty]
    rfl
  refine ⟨witness_legacyEnv, rfl, rfl, by decide, witness_resolves, by decide,
    by rw [← eq]; exact size, by decide, ?_⟩
  obtain ⟨_, _, j, _, _, _, _, _, _, init, _, _, _, _, before, _⟩ :=
    (SbpfEvidence.CounterRuns.statesRun h ok input regions size bytes).entry
  rw [← eq, ← guest_initial (d := counter h) sr.buffer 0]
  rcases init with rfl | rfl <;> exact before

/-- The readback equation and a nontrivial bank write, including the charge. -/
theorem counter_write (h : SbpfFiles.IsCounter rc) :
    ∃ sr, SerializedEntry (counter h) tCharged instr0 sr ∧
      let o := outcome (counter h) increment tCharged instr0 sr.preLens
      o.result = .ok () ∧ o.cu = 199890 ∧
      o.txn.accounts[0]? = some (payerAcc0 4995000) ∧ o.txn.accounts[1]? = some (counterAcc0 10#64) := by
  have pf := counterRun_proves
  rw [← counter_statement h] at pf
  obtain ⟨sr, ser, exe⟩ := (counter_entry h).executes rfl pf
  have done := SbpfEvidence.CounterRuns.counter_counts h
  change (bpfExecute (executeInstrN 1 env0) env0 tCharged instr0 200000
    ⟨(counter h).rc.loaded, (counter h).rc.loaded.toProgram env0.features⟩ false).result = .ok () ∧ _ at done
  have out : outcome (counter h) increment tCharged instr0 sr.preLens =
      bpfExecute (executeInstrN 1 env0) env0 tCharged instr0 200000
        ⟨rc.loaded, rc.loaded.toProgram env0.features⟩ false := exe.symm
  refine ⟨sr, ser, ?_, rfl, ?_⟩
  · rw [out]; exact done.1
  · rw [out]; exact done.2

/-- A v0 call on an input of 51 bytes. The dummy program only calls its helper
and exits. No program or evidence from this example enters settlement. -/
def v0 : DeployedSparse env0 where
  key := counterProg0
  elf := splElf
  rc := splRc
  v0 := true
  version := by decide +kernel
  gaps := by decide +kernel
  code := splCode0
  code_eq := by decide +kernel
  code_lt := by decide
  entry := 0#64
  entry_eq := by decide +kernel
  entry_lt := by decide
  ro := splRo0
  ro_lt := by simp only [splRo0, List.length_map, List.length_range]; decide +kernel
  ro_size := by simp [splRo0]
  ro_bytes := fun k hk => by simp [splRo0] at hk ⊢

def ping : Call := ⟨51#64, [], [], 4#64⟩
def ask : InstrInfo := { programIdx := 2, accounts := #[], data := ByteArray.mk #[7, 8, 9] }
def txn : TxnCtx := { tCharged with stack := [⟨ask, 0⟩] }

theorem ping_entry : Entry v0 ping txn ask :=
  ⟨witness_legacyEnv, rfl, rfl, by decide, fun i hi => absurd hi (Nat.not_lt_zero _),
    by decide, by decide +kernel, by decide, fun _ h => nomatch h⟩

theorem ping_executes : Executes v0 ping txn ask :=
  ping_entry.executes rfl (proves_of_eval (by decide +kernel))

theorem ping_over_budget : ¬ Entry v0 { ping with cu := 200001#64 } txn ask :=
  fun e => absurd e.units (by decide)

#assert_std_axioms counter_entry counter_write ping_entry ping_executes ping_over_budget

end SolanaLift.SolanaSquared.SbpfGeneral.Examples
