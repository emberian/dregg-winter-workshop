-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Cfg.Ports

/-! Producer check across the CLI boundary. The emitted groups are obtained
from registration and the selected witness function on a serialized input.
No properties of a byte decoder are assumed here. -/
namespace SolanaLift.Cfg.Branch.Example
open SolanaLift.Path SolanaLift.Path.RunDump Trjitt.Sbpf
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

def dump : Run :=
  let inputs := match Svm.serializeParameters (.ofFeatures env.features) tx ix false with
    | .ok sr => (sr.inputRegions tx ix).map (fun r =>
        Region.mk r.vaddrOffset r.data.size r.writable 0 r.data)
    | .error _ => #[]
  {index := 0, depth := 1, parent := none, tx := 0, version := 3, entryPc := 0
   textOff := 120, textHash := 0, textWords := 3, vasAdjust := true, elf
   regs := entryRegs offset, cu := 3, heapSize := env.heapSize, stackSize := Svm.stackMax
   input := inputs, sys := #[], status := 0, steps := 2, r0 := 0, cuLeft := 1, final := #[]}

/-- Expose the result immediately before encoding. -/
def exportRows (d : Run) : Except String Codec.Witness := do
  let (im,p) ← program d
  unless d.vasAdjust do throw "expected mapped VAS"
  let (_,produce) ← registration d.elf im p
  produce d

theorem encodes (d : Run) :
    buildWitness d = (exportRows d).map Codec.Witness.encode := by
  unfold buildWitness exportRows
  cases program d with
  | error e => rfl
  | ok ip =>
    rcases ip with ⟨im,p⟩
    cases d.vasAdjust <;> simp [Except.map, Bind.bind, Except.bind, Pure.pure, Except.pure]
    all_goals
      cases registration d.elf im p with
      | error e => rfl
      | ok kp => cases kp.2 d <;> rfl

theorem emits : (match exportRows dump with | .ok _ => true | .error _ => false) = true := by
  decide +kernel

def output : Codec.Witness :=
  match h : exportRows dump with
  | .ok w => w
  | .error _ => False.elim (by
    have he := emits
    rw [h] at he
    contradiction)

theorem emitted : buildWitness dump = .ok output.encode := by
  rw [encodes]
  unfold output
  split
  · rename_i h
    rw [h]
    rfl
  · rename_i h
    have he := emits
    rw [h] at he
    contradiction

theorem exported_ports :
    Wired 0x10255 0x1000000b7 0x95 offset 3 output.groups[0]! output.groups[1]! := by
  refine ⟨⟨⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩, ?_, ?_,
    List.Perm.of_eq ?_, ⟨?_,?_⟩, ⟨?_,?_,?_⟩⟩ <;> decide +kernel

theorem exported_execution (invoke : Svm.Invoker) :
    buildWitness dump = .ok output.encode ∧
    ∃ sr out sv, Svm.serializeParameters (.ofFeatures env.features) tx ix false = .ok sr ∧
      runFuel cert.prog defaultSyscallHandler 2
        (spaceVm cert.image cert.prog (shape env tx ix sr)
          (legacyBuf (.ofFeatures env.features) tx ix .bpfLoader) 3) = .halt .ok out ∧
      out.getReg 0 = 0 ∧ sv.cu = 1 ∧
      Svm.bpfExecute invoke env tx ix 3 ⟨cert.loaded, cert.loaded.toProgram env.features⟩ false =
        Svm.bpfReturn (.ofFeatures env.features) sr tx ix false sv := by
  refine ⟨emitted, ?_⟩
  have count : ix.accounts.size ≤ Svm.maxInstrAccounts := by decide
  have key : tx.programKey? ix = some .bpfLoader := rfl
  obtain ⟨sr,ok,_,ha,_⟩ := serialize_mapped (.ofFeatures env.features) rfl rfl tx ix
    .bpfLoader count key resolves
  have small : (legacyBuf (.ofFeatures env.features) tx ix .bpfLoader).size ≤ 2^32 := by
    rw [legacyBuf_size]
    decide +kernel
  have addr : arg env.features sr = offset := by
    rw [legacyRecords_size'] at ha
    change UInt64.ofNat sr.instrDataAddr = _
    rw [ha]
    rfl
  have sat : Satisfied (slot cert.image 0) (slot cert.image 1) (slot cert.image 2)
      (arg env.features sr) (3 - Svm.heapCost env.heapSize) (readLane output.groups[0]!) (readLane output.groups[1]!) := by
    rw [addr]
    rw [show slot cert.image 0 = 0x10255 by decide +kernel,
        show slot cert.image 1 = 0x1000000b7 by decide +kernel,
        show slot cert.image 2 = 0x95 by decide +kernel]
    exact (ports_sound exported_ports).1
  obtain ⟨out,sv,run,code,_,_,left,exec⟩ := sbpfCfg_circuit_sat_refines_svm invoke env cert
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨rfl,rfl⟩ count key resolves small 3 (by decide) (by decide) ok sat
  have hz : readLane output.groups[1]! 8 = 0 := by decide +kernel
  have hl : readLane output.groups[1]! 20 = 1 := by decide +kernel
  rw [hz] at run code
  rw [hl] at left
  exact ⟨sr,out,sv,ok,run,code,left,exec⟩

#assert_std_axioms encodes emits emitted exported_ports exported_execution
end SolanaLift.Cfg.Branch.Example
