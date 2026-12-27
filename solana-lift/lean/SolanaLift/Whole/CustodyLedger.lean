-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SolanaSquared.MainnetEvalSettledLedger
import SolanaLift.Whole.CustodyExtraction

/-!
# The ledger under a one-batch custody receipt

Use the full room that passed the circuit checks, including the header,
programs and wiring. The rows file for the image builder drops some of these.

* With the extracted trace in hand, `settled_ledger_of_extraction` eliminates
  the groundless branch using that trace's entry, lanes and links.
* `settled_ledger_counted` starts further back. `CustodyExtraction.Reads` is
  still required. Once all the exported claims hold on one list member, the
  coprocessor proofs must give the wiring, gates, hash answers, covered queries
  and links of the plain trace decoded from that member. This step has its own
  extraction and binding obligations. Neither interactive count below prices
  those obligations or the selection of a Fiat–Shamir transcript.
-/

namespace SolanaLift.SolanaSquared.Whole

open Dsig.LastProof.Ext (Ext)
open Dsig.LastProof (memWord)
open SolanaLift.LastProof (Plan Bytes)
open SolanaLift.Vault (Past_)
open SolanaLift.Vault.Clean (SettleInput wordsAt v3StateRoot)
open PanZk.Zkvm.HiddenSponge (turbo)
open PanZk.Zkvm.SemVmLinks (Trace)
open PanZk.Zkvm.SolanaSquared (Action Config L2State)
open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

section
variable {ι M P : Type} {d : Deployment Ext ι M} {r : Past_} {vault receipt : Dg}
  {R : Room Ext} {c : Check Ext P} {p : Plan} {I state : Bytes} {base : UInt64} {Q : Asked} {cfg : Config}
  (a : CleanAssumes d) (hr : r ∈ d.setup.runs) (req : SettleInput r vault receipt)
  (e : MultiEvidence R c p I state base) (room : CustodyRoom R custodyBookWords) (same : ReceiptAt (r.before receipt) state base)
  (bc : BookCfg turbo Q cfg) {st : L2State} (g : Good st) (w : StateIn turbo Q st) (ri : RootIn turbo Q st)
  (under : rootIs (rootOf turbo st) (wordsAt (r.before vault) v3StateRoot))
  (own : List Record) (before : Dg) (few : own.length < 2 ^ 64)
  (chained : (frameOf c.stmt).inbox = if own = [] then Dg.zero else linked keccakF24 before own)
  (consumed : (frameOf c.stmt).consumedTo = w64 st.inbox + w64 own.length)
  (queue : ∀ j (hj : j < own.length), cfg.deposits[st.inbox + j]? = some (depositOf turbo own[j]))

include a hr req e room same bc g w ri under few chained consumed queue

/-- The ledger result specialized to the extracted trace of the verifier's table. -/
theorem settled_ledger_of_extraction {T : Trace}
    (rows : CustodyExtraction.Rows R (R.circuit.streams (memWord c.table)) T)
    (covered : CustodyExtraction.Covered Q T) (links : T.LinksOk custodyBook) :
    c.Unlucky R ∨ e.view.Broke ∨ Broken turbo Q ∨
      PrefixConflict turbo (frameOf c.stmt) st.inbox before own ∨
      ∃ (inst : Dg) (here : Word × Word × Word) (ds es : List Crossing) (acts : List (Action Seal)) (st' : L2State),
        SettledActions turbo Q (keccakPerm 12) cfg c.stmt (wordsAt (r.after vault) v3StateRoot) st own inst here ds es acts st' := by
  have result := settled_ledger (π := keccakPerm 12) a hr req e room same bc g w ri under own before few chained consumed queue
  exact result.imp_right fun rest => rest.imp_right fun h =>
    h.resolve_left (Check.not_groundless_of_extraction room rows covered links)

/-- Preserve the actual acceptance and frame alongside the ledger witness.
No hash or inbox failure is charged to the opening or batch. -/
theorem settled_ledger_counted {x : CustodyOpening.Site} {ms : List CustodyOpening.Member}
    {decode : (Nat → Nat) → Trace} (site : CustodyOpening.Installed x R)
    (ev : x.ListEvidence (R.circuit.streams (memWord c.table)) ms)
    (read : CustodyExtraction.Reads R (R.circuit.streams (memWord c.table)) Q x ms decode) :
    let S := R.circuit.streams (memWord c.table)
    c.Unlucky R ∨ e.view.Broke ∨ x.OpeningSmall S ms ∨ (∃ m ∈ ms, x.BatchSmall S m) ∨
      SettledRun R custodyBookWords c.stmt r vault receipt S ∧
      (frameOf c.stmt).words.map BitVec.toNat = c.stmt ∧
      SettledBy turbo Q (keccakPerm 12) (dgIn c.stmt 4) (dgIn c.stmt 0) (frameOf c.stmt) ∧
      (Broken turbo Q ∨ PrefixConflict turbo (frameOf c.stmt) st.inbox before own ∨
        ∃ (inst : Dg) (here : Word × Word × Word) (ds es : List Crossing) (acts : List (Action Seal)) (st' : L2State),
          SettledActions turbo Q (keccakPerm 12) cfg c.stmt (wordsAt (r.after vault) v3StateRoot) st own inst here ds es acts st') := by
  rcases e.settled_frame room same (a.settled hr req) site ev read with
    unlucky | broke | opening | batch | ⟨run, words, frame⟩
  · exact .inl unlucky
  · exact .inr (.inl broke)
  · exact .inr (.inr (.inl opening))
  · exact .inr (.inr (.inr (.inl batch)))
  rcases settled_ledger (π := keccakPerm 12) a hr req e room same bc g w ri under own before few chained consumed queue with
    unlucky | broke | bad | ledger
  · exact .inl unlucky
  · exact .inr (.inl broke)
  · exact absurd frame bad.2
  · exact .inr (.inr (.inr (.inr ⟨run, words, frame, ledger⟩)))

end

#assert_std_axioms settled_ledger_of_extraction settled_ledger_counted

end SolanaLift.SolanaSquared.Whole
