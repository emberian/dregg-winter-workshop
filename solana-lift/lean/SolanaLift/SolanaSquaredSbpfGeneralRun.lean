-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SolanaSquaredSbpfGeneralJoined
import SolanaLift.SolanaSquaredSbpfGeneralDirectory
import SolanaLift.SolanaSquaredSbpfGeneralLegacy
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInputRun
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInputSound
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceAsks

/-! # From the checked invocation to the bank

The parsed instruction, selected image, account sequence, dictionary and
cost are projections of one invocation. Only the comparison with the bank
table uses a byte equality. There is no before-column or successful return
premise here.
-/

namespace SolanaLift.SolanaSquared.SbpfGeneral

open Svm PanZk.Zkvm PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book (Comp Asked IsComp Word Dg w64 Broken)
open PanZk.Zkvm.SolanaSquared.SbpfEvidence
open SolanaLift.SolanaSquared.SbpfEvidence (LegacyEnv pubkeyOfDg)
open SolanaLift.Refine (Resolves)

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel}
  {p next : Word} {claim : Dg} {rows : List AccountRow} {Program Curve : RegionPost}
  {env : ExecEnv} {d : DeployedSparse env} {t : TxnCtx} {instr : InstrInfo}

structure BankInput (r : JoinedRun H Q mem sponge p claim next) (d : DeployedSparse env)
    (t : TxnCtx) (instr : InstrInfo) : Prop where
  legacy : LegacyEnv env
  height : t.stackHeight = 1
  address : r.key = d.key
  key : t.programKey? instr = some (pubkeyOfDg r.key)
  count : instr.accounts.size ≤ maxInstrAccounts
  resolves : Resolves t instr
  bytes : d.buffer t instr = legacyBytes mem p r.dataAt r.len r.key

def invocation (r : JoinedRun H Q mem sponge p claim next) (tape : List SbpfWordSem.CallRecord) :=
  callAt mem r.machine.dict r.machine.hdr r.inputLen (r.advice.getD 3 0#64) tape

theorem posted_entry (r : JoinedRun H Q mem sponge p claim next)
    (hs : IsComp H Q sponge) (sparse : SparseLifted mem sponge (r.advice.getD 0 0#64) r.machine.ret)
    (accounts : AccountSequence H Q mem Program Curve p r.effects.invoked rows)
    (count : r.changes = w64 (rows.map (AccountRow.changed mem)).sum)
    (bank : BankInput r d t instr) (tape : List SbpfWordSem.CallRecord) :
    Entry d (invocation r tape) t instr := by
  obtain ⟨size, small, _, _, bytes⟩ := r.serialized hs sparse accounts count
  exact Entry.of_serialized bank.legacy bank.height (by rw [← bank.address]; exact bank.key)
    bank.count bank.resolves (Nat.le_of_lt_succ r.cu) bank.bytes rfl
    (header_rows r.machine.checked hs sparse).2 size small bytes

theorem posted_executes (r : JoinedRun H Q mem sponge p claim next)
    {inst root : Dg} (hs : IsComp H Q sponge) (nb : ¬ Broken H Q)
    (manifest : Manifest mem sponge inst) (deployment : Deployment H Q mem root)
    (pins : Installed H Q mem root d)
    (accounts : AccountSequence H Q mem Program Curve p r.effects.invoked rows)
    (count : r.changes = w64 (rows.map (AccountRow.changed mem)).sum)
    (bank : BankInput r d t instr)
    (policy : ∀ tape, RunTape H mem (r.advice.getD 0 0#64) (r.machine.hdr.getD 44 0#64)
        (r.machine.hdr.getD 45 0#64) r.machine.calls tape →
      tape = [] ∨ Rent.Bank env ∧ Destinations env tape) :
    let tape := traceTape mem (r.advice.getD 0 0#64) r.machine.hdr
    RunTape H mem (r.advice.getD 0 0#64) (r.machine.hdr.getD 44 0#64)
        (r.machine.hdr.getD 45 0#64) r.machine.calls tape ∧
      (Executes d (invocation r tape) t instr ∨ d.NameClash H r.image ∨ d.DeployedClash H r.image ∨
        SbpfChipletSound.Clash (compToH H) sponge
          (SbpfSparseSound.sparseBlocks (d.statement (invocation r tape)) (compToH H)
            SbpfChipletSound.zeroD)) := by
  have length : r.image.length = 18 := by rw [r.layout.selected, heapWords_length]
  have named : d.Named H r.image := by
    rw [r.layout.selected]
    exact pins.named nb (deployment.resolve manifest r.layout.lookup r.layout.present) bank.address
  have e := posted_entry r hs (r.sparse manifest.tabs) accounts count bank []
  exact (machine_executes hs manifest.tabs (provides_touches hs) asks_provides
    r.machine length named e policy).2

#assert_std_axioms posted_entry posted_executes

end SolanaLift.SolanaSquared.SbpfGeneral
