-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.TrjittBatch.Production

/-! Construct the hypotheses of the decoded receiver from the runtime's
invocation and a recompiled record. The runtime chooses the program bytes,
handler and transaction state independently of the record. -/
namespace SolanaLift.TrjittBatch
open Cfg Cfg.Receiver
set_option autoImplicit false

structure Admitted where
  row : Invocation
  checked : Checked row
  balance : row.send.Perm row.recv

/-- Refuse mismatched code, bad mapping, out-of-range rows, missing
handler calls, and unbalanced continuations before exporting a row. -/
def admit (invoke : Svm.Invoker) (env : Svm.ExecEnv) (txn : Svm.TxnCtx)
    (ix : Svm.InstrInfo) (cu : Nat) (elf : ByteArray) (d : Path.RunDump.Run) :
    Except String Admitted := do
  let (k,w,_) ← Emit.compileOpened Trjitt.Ir.FusedPipeline.optimizePackedFusedFull.run d
  unless k.elf == elf do throw "runtime deployed a different ELF"
  if hv : env.features.active .virtual_address_space_adjustments = true then
    if hd : env.features.active .account_data_direct_mapping = true then
      if hn : w.accounts.size ≤ 130 then
        match hl : Svm.Elf.load (Svm.Elf.configFor env.features false) k.elf with
        | .error _ => throw "loader refused"
        | .ok loaded =>
          if valid : loaded.valid env.features false = true then
            match hs : Svm.serializeParameters (.ofFeatures env.features) txn ix false with
            | .error _ => throw "serialization failed"
            | .ok sr =>
              let j : Job := ⟨invoke,env,txn,ix,cu,loaded,sr⟩
              match hp : prepare j k w with
              | none => throw "local instruction, mapping or gate validation failed"
              | some cuts =>
                let x : Invocation := ⟨j,k,w,cuts⟩
                if he : x.send.isPerm x.recv = true then
                  return ⟨x,⟨⟨hv,hd⟩,hl,valid,hs,hn,hp⟩,List.isPerm_iff.mp he⟩
                throw "unbalanced execution"
          throw "program verification failed"
      throw "too many input regions"
    throw "direct mapping required"
  throw "adjusted address space required"

theorem Admitted.batch {n : Nat} (xs : Fin n → Admitted) (positive : 0 < n) :
    TrjittSlabBatch (fun i => (xs i).row) :=
  pack positive (fun i => (xs i).checked) (fun i => (xs i).balance)

theorem Admitted.execution (x : Admitted) :
    ∃ path z, Execution x.row.job x.row.key x.row.data x.row.cuts path z ∧
      x.row.job.execute = x.row.job.returned z ∧
      x.row.job.execute.cu + x.row.data.used.toNat = x.row.data.budget.toNat := by
  have sat := Admitted.batch (fun _ : Fin 1 => x) (by decide)
  obtain ⟨path,z,e⟩ := (accepted sat 0).trace
  exact ⟨path,z,e,e.result,e.meter⟩

#assert_std_axioms admit Admitted.batch Admitted.execution
end SolanaLift.TrjittBatch
