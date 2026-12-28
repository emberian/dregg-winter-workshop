-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SolanaSquaredSbpfGeneralMachine
import SolanaLift.SolanaSquaredSbpfGeneralName
import SolanaLift.SolanaSquaredSbpfGeneralExecute

/-! # The machine in region 25 runs on the bank

The tape is obtained from the checked calls in the outer run. Even a
deserialization failure has a specified outcome. No successful write is
assumed and no account projection is needed here.
-/

namespace SolanaLift.SolanaSquared.SbpfGeneral

open Svm PanZk.Zkvm PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SolanaSquared.Book (Comp Asked IsComp Word headD50)
open PanZk.Zkvm.SolanaSquared.SbpfEvidence
open PanZk.Zkvm.SbpfWordSem (sysGetRent sysGetSysvar inputBase)

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel}
  {base segs len cu changes : Word} {img : List Word}
  {env : ExecEnv} {d : DeployedSparse env} {txn : TxnCtx} {instr : InstrInfo}

/-- The extra runtime restrictions on output locations. The tape length,
shape, data, cost and alignment are already consequences of the book. -/
def Destinations (env : ExecEnv) (t : List SbpfWordSem.CallRecord) : Prop :=
  ∀ r ∈ t, (r.hash = sysGetRent → (r.args.getD 0 0#64).toNat < inputBase.toNat) ∧
    (r.hash = sysGetSysvar → env.features.active .syscall_parameter_address_restrictions = true →
      (r.args.getD 1 0#64).toNat < inputBase.toNat)

theorem machine_executes
    (hs : IsComp H Q sponge)
    (tabs : OpTabBothOk mem (mem 14#64).1 (mem 14#64).2)
    (touch : Provides (BookSem sbpfEvidenceBook mem sponge) 26 7 (TouchesOk H Q mem))
    (asks : Provides (fun r => BookSem sbpfEvidenceBook mem sponge r ∧ r.fuelIn.toNat < 2 ^ 31)
      38 0 (AsksOk mem (2 ^ 31)))
    (m : MachineRun H Q mem sponge base segs len cu img changes) (length : img.length = 18)
    (named : d.Named H img)
    (entry : Entry d (callAt mem m.dict m.hdr len cu []) txn instr)
    (policy : ∀ t, RunTape H mem base (m.hdr.getD 44 0#64) (m.hdr.getD 45 0#64) m.calls t →
      t = [] ∨ Rent.Bank env ∧ Destinations env t) :
    TouchResult H Q mem m.dict segs (m.hdr.getD 18 0#64) changes ∧
    ∃ t, RunTape H mem base (m.hdr.getD 44 0#64) (m.hdr.getD 45 0#64) m.calls t ∧
      (let c := callAt mem m.dict m.hdr len cu t
       Executes d c txn instr ∨ d.NameClash H img ∨ d.DeployedClash H img ∨
         SbpfChipletSound.Clash (compToH H) sponge
           (SbpfSparseSound.sparseBlocks (d.statement c) (compToH H) SbpfChipletSound.zeroD)) := by
  obtain ⟨seen, t, tape, r, image, _, _⟩ := machine_receipt d hs tabs touch asks m length
  refine ⟨seen, t, tape, ?_⟩
  let c := callAt mem m.dict m.hdr len cu t
  have initial : Entry d c txn instr :=
    ⟨entry.legacy, entry.height, entry.key, entry.count, entry.resolves, entry.units,
      entry.size, entry.small, entry.before⟩
  have ok : TapeOk env c := by
    rcases policy t tape with empty | ⟨bank, loc⟩
    · exact Or.inl empty
    · exact Or.inr ⟨bank, fun r hr => ⟨tape.records r hr, (loc r hr).1, (loc r hr).2⟩⟩
  rcases named.resolve length with eq | bad | bad
  · have name : headD50 (programNameSpec r.img) = d.name H := by rw [image, eq]; rfl
    rcases r.executes hs name initial ok with done | clash | clash
    · exact Or.inl done
    · rw [image] at clash
      exact Or.inr (Or.inl clash)
    · exact Or.inr (Or.inr (Or.inr clash))
  · exact Or.inr (Or.inl bad)
  · exact Or.inr (Or.inr (Or.inl bad))

#assert_std_axioms machine_executes

end SolanaLift.SolanaSquared.SbpfGeneral
