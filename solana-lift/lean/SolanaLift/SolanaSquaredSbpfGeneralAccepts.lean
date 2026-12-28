-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SolanaSquaredSbpfGeneralRun
import SolanaLift.SolanaSquaredSbpfGeneralLedger
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceLedger

/-! # The invocation-only receiver on an actual joined account projection

The old receiver's StatesRun requires every recorded call to be a CPI.
Here we check its scope by the header's count of tape cells, which includes
the final zero cell. For checked rent records use posted_executes instead.
-/

namespace SolanaLift.SolanaSquared.SbpfGeneral

open Svm PanZk.Zkvm PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared (Backend)
open PanZk.Zkvm.SolanaSquared.Book (Comp Asked IsComp Word Dg Broken stOf feeW wide)
open PanZk.Zkvm.SolanaSquared.SbpfEvidence

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {sponge : SpongeRel} {mem : Heap}
  {p next : Word} {claim inst root : Dg} {env : ExecEnv} {reader : Reading} {P : Type}
  {rows : List AccountRow} {curve : RegionPost}

/-- Read the actual projected statement even for nonempty rent tapes.
The walk uses only the dictionary, which is independent of the tape.
The literal empty list in the type of v does not constrain the run tape. -/
theorem posted_success (r : JoinedRun H Q mem sponge p claim next)
    {d : DeployedSparse env} {t₀ t : TxnCtx} {instr : InstrInfo}
    {key : Nat → Dg} {mark : Dg → Option Word}
    (hs : IsComp H Q sponge) (nb : ¬ Broken H Q)
    (manifest : Manifest mem sponge inst) (deployment : Deployment H Q mem root)
    (pins : Installed H Q mem root d) (pr : r.Projection curve rows)
    (bank : BankInput r d t instr)
    (policy : ∀ tape, RunTape H mem (r.advice.getD 0 0#64) (r.machine.hdr.getD 44 0#64)
        (r.machine.hdr.getD 45 0#64) r.machine.calls tape →
      tape = [] ∨ Rent.Bank env ∧ Destinations env tape)
    (v : ReadsRun d (invocation r []) t₀ t instr key mark (written rows))
    (cols : ∀ a ∈ rows, a.view.program = false → v.Columns H mem a) :
    let tape := traceTape mem (r.advice.getD 0 0#64) r.machine.hdr
    RunTape H mem (r.advice.getD 0 0#64) (r.machine.hdr.getD 44 0#64)
        (r.machine.hdr.getD 45 0#64) r.machine.calls tape ∧
      ((let o := bankRun d t instr
        let sv := stOf r.tx r.slot feeW (.posted :: rows.flatMap AccountRow.items)
        o.result = .ok () ∧ o.cu = 200000 - (r.advice.getD 3 0#64).toNat ∧
        o.txn = v.walk.result ∧ FeeCharged t₀ t 0 sv.fee ∧
        (∀ i ∉ written rows, o.txn.accounts[i]? = t₀.accounts[i]?) ∧
        sv.before = (written rows).map (fun i =>
          (wide (key i), some ((readingOf H (key i) (mark (key i))).account (acct t₀ i)))) ∧
        sv.after = (written rows).map (fun i =>
          (wide (key i), (readingOf H (key i) (mark (key i))).account
            (ledgerAfter (acct t i) (acct o.txn i))))) ∨
       d.NameClash H r.image ∨ d.DeployedClash H r.image ∨
       SbpfChipletSound.Clash (compToH H) sponge
         (SbpfSparseSound.sparseBlocks (d.statement (invocation r tape)) (compToH H)
           SbpfChipletSound.zeroD)) := by
  obtain ⟨checked, result⟩ :=
    posted_executes r hs nb manifest deployment pins pr.accounts pr.count bank policy
  refine ⟨checked, result.imp_left ?_⟩
  rintro ⟨sr, ser, run⟩
  have eq : bankRun d t instr =
      { txn := v.walk.result, cu := 200000 - (r.advice.getD 3 0#64).toNat, result := .ok () } :=
    run.trans (v.outcome_eq ser)
  dsimp only
  rw [eq, v.row_items pr.accounts rfl cols]
  exact ⟨rfl, rfl, rfl, v.charged,
    fun i hi => (v.walk.off v.covers hi).trans (v.charged.rest i (fun e => hi (e.symm ▸ v.payer))),
    v.before H r.tx r.slot, v.after H r.tx r.slot⟩

structure ReceiverInput (env : ExecEnv) (reader : Reading) (root : Dg)
    (r : JoinedRun H Q mem sponge p claim next) (rows : List AccountRow) where
  d : DeployedSparse env
  installed : Installed H Q mem root d
  t₀ : TxnCtx
  t : TxnCtx
  instr : InstrInfo
  bank : BankInput r d t instr
  noRecords : r.machine.hdr.getD 45 0#64 = 1#64
  key : Nat → Dg
  mark : Dg → Option Word
  view : Entry d (invocation r []) t instr →
    ReadsRun d (invocation r []) t₀ t instr key mark (written rows)
  columns : ∀ e, ∀ a ∈ rows, a.view.program = false → (view e).Columns H mem a
  agrees : ∀ e, (view e).Agrees H reader
  unique : ¬ d.NameClash H r.image ∧ ¬ d.DeployedClash H r.image

/-- The receipt, entry, ordered statement and account columns all refer to
this invocation. No backend judgment or successful VM result is a premise. -/
theorem accept_projection (r : JoinedRun H Q mem sponge p claim next)
    (hs : IsComp H Q sponge) (nb : ¬ Broken H Q) (manifest : Manifest mem sponge inst)
    (selected : Selected H Q mem sponge root r.key (r.advice.getD 11 0#64) r.layout.ptr)
    (sparse : SparseLifted mem sponge (r.advice.getD 0 0#64) r.machine.ret)
    (pr : r.Projection curve rows) (a : ReceiverInput env reader root r rows) (be : Backend P) :
    ∃ proof, (withRuns (compToH H) env reader be).ordered
      (stOf r.tx r.slot feeW (.posted :: rows.flatMap AccountRow.items)) proof = true := by
  have len : r.image.length = 18 := by rw [r.layout.selected, heapWords_length]
  obtain ⟨_, tape, checked, receipt, image, _, _⟩ :=
    machine_receipt a.d hs manifest.tabs (provides_touches hs) asks_provides r.machine len
  have empty : tape = [] := by
    have size := checked.length
    rw [a.noRecords] at size
    change (SbpfWordSem.tapeCells tape).length = 1 at size
    cases tape with
    | nil => rfl
    | cons hd tl =>
      simp only [SbpfWordSem.tapeCells, List.flatMap_cons, SbpfWordSem.CallRecord.cells,
        List.length_append, List.length_cons, List.length_nil] at size
      omega
  subst tape
  have named : a.d.Named H receipt.img := by
    rw [image, r.layout.selected]
    exact a.installed.named nb selected a.bank.address
  have e := posted_entry r hs sparse pr.accounts pr.count a.bank []
  rcases (a.view e).acceptsRows pr.accounts rfl (a.columns e) receipt hs named rfl
      r.tx r.slot reader (a.agrees e) be with ok | bad | bad
  · exact ok
  · rw [image] at bad
    exact (a.unique.1 bad).elim
  · rw [image] at bad
    exact (a.unique.2 bad).elim

/-- The unfolded AcceptsIn contract. The extra input is attached to the
particular projected invocation under consideration. Specialize curves to
the verified wallet relation at the closing boundary. -/
theorem accepts_in (curves : Heap → RegionPost)
    (hs : IsComp H Q sponge) (nb : ¬ Broken H Q)
    (envFor : Dg → Dg → ExecEnv) (read : Dg → Dg → Reading) (be : Dg → Dg → Backend P) :
    ∀ (m : Heap) (ins start : Dg) (at_ : Word) (cl : Dg) (stop : Word)
      (r : JoinedRun H Q m sponge at_ cl stop) (xs : List AccountRow),
      Deployment H Q m start → Manifest m sponge ins →
      Selected H Q m sponge start r.key (r.advice.getD 11 0#64) r.layout.ptr →
      SparseLifted m sponge (r.advice.getD 0 0#64) r.machine.ret →
      r.Projection (curves m) xs →
      Nonempty (ReceiverInput (envFor ins start) (read ins start) start r xs) →
      ∃ proof, (withRuns (compToH H) (envFor ins start) (read ins start) (be ins start)).ordered
        (stOf r.tx r.slot feeW (.posted :: xs.flatMap AccountRow.items)) proof = true := by
  rintro m ins start at_ cl stop r xs _ manifest selected sparse pr ⟨a⟩
  exact accept_projection r hs nb manifest selected sparse pr a (be ins start)

#assert_std_axioms posted_success accept_projection accepts_in

end SolanaLift.SolanaSquared.SbpfGeneral
