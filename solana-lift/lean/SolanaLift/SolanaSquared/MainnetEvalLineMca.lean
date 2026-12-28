-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SolanaSquared.MainnetEvalRecordedLedger
import SolanaLift.LastProof.OpeningRbr

/-!
# The settled ledger from recorded calls and one cited statement about the opening

`settled_ledger_from_calls` takes a `RecordedOpening`. Its field `sound` is the round-by-round
soundness of the last proof's opening (`Opening.OpeningSound`).
`OpeningRbr.multiPlan_openingSound_of_lineMca` proves that field for the plan of the recorded
calls from `OpeningRbr.InterleavedLineMca` at each round's code.
`RecordedOpening.ofLineMca` builds the record from the recorded calls, the input identifications
and that statement, and `settled_ledger_from_calls_of_lineMca` is the same conclusion as
`settled_ledger_from_calls` for it.

The coins are still drawn ones here, as in `settled_ledger_from_calls`.
-/

namespace SolanaLift.SolanaSquared.Whole
open SolanaLift.Asm SolanaLift.Vault SolanaLift.LastProof SolanaLift.LastProof.OpeningRun
open SolanaLift.LastProof.OpeningRbr (InterleavedLineMca roundDim multiPlan_openingSound_of_lineMca)
open SolanaLift.Vault.Clean (SettleInput wordsAt v3StateRoot v3ConsumedSeq)
open Dsig.LastProof.Ext Dsig.Piop
open Dsig.LastProof (cellAt bitE memWord)
open PanZk.Zkvm.LastProofSteps (colsOf)
open PanZk.Zkvm.HiddenSponge (turbo)
open PanZk.Zkvm.SemVmLinks (Trace)
open PanZk.Zkvm.SolanaSquared (Action Config L2State)
open PanZk.Zkvm.SolanaSquared.Book
open Trjitt.Sbpf

set_option autoImplicit false

/-- The record of `settled_ledger_from_calls`, with its field `sound` proved from
`InterleavedLineMca` at each round of the plan. The other fields are the caller's, as before. -/
noncomputable def RecordedOpening.ofLineMca
    {P : Type} {R : Room Ext} {c : Check Ext P} {p : Plan} {I state : Bytes} {base : UInt64}
    (image : MachineCalls.Image p (RecordedOpening.cap R p))
    (calls : List (MachineCalls.Call image.out))
    (runs : MachineCalls.Recorded image calls I state base)
    (load : ∀ x ∈ calls, x.vm.mem.rodata.data = image.out.image.rodata)
    (size : p.k = R.circuit.k)
    (cols : p.cols = colsOf R.circuit)
    (fits : p.cols.isSome = true → R.circuit.base + 64 ≤ 2 ^ p.k)
    (statement : c.stmt = (stmtOf I).take 32)
    (padding : ∀ j, 32 ≤ j → j < statementWords → get64 I (adr (statementAt + 8*j)) = 0)
    (challenges : c.coins = Front.coins p (circuitName p (RecordedOpening.cap R p)) I)
    (messages : c.sent = Front.sent p (circuitName p (RecordedOpening.cap R p)) I)
    (hmca : ∀ i, i < p.rounds.length →
      InterleavedLineMca Opening.alphabet (OracleView.roots (p.rounds[i]!).D)
        (p.rounds[i]!).D (roundDim p i) (Opening.msOf p i)) :
    RecordedOpening R c p I state base :=
  ⟨image, calls, runs, load, size, cols, fits, statement, padding, challenges, messages,
    multiPlan_openingSound_of_lineMca image.plan hmca⟩

/-- `settled_ledger_from_calls` with the opening's soundness taken from `InterleavedLineMca`:
the same premises about the run, the table, the room, the site and the ledger, and the same
conclusion, for the record `RecordedOpening.ofLineMca` builds. -/
theorem settled_ledger_from_calls_of_lineMca
    {ι M P : Type} {d : Deployment Ext ι M} {r : Past_} {vault receipt : Dg}
    {R : Room Ext} {c : Check Ext P} {p : Plan} {I state : Bytes} {base : UInt64} {Q : Asked} {cfg : Config}
    {g m : GuestMem} {A : Nat → Nat} {D l : Nat}
    (a : CleanAssumes d) (hr : r ∈ d.setup.runs) (req : SettleInput r vault receipt)
    (s : SettleOnce d.setup.day d.setup.keccak d.setup.asked d.setup.program d.setup.vaults r vault receipt g m A D l)
    (image : MachineCalls.Image p (RecordedOpening.cap R p))
    (calls : List (MachineCalls.Call image.out))
    (runs : MachineCalls.Recorded image calls I state base)
    (load : ∀ x ∈ calls, x.vm.mem.rodata.data = image.out.image.rodata)
    (size : p.k = R.circuit.k)
    (cols : p.cols = colsOf R.circuit)
    (fits : p.cols.isSome = true → R.circuit.base + 64 ≤ 2 ^ p.k)
    (statement : c.stmt = (stmtOf I).take 32)
    (padding : ∀ j, 32 ≤ j → j < statementWords → get64 I (adr (statementAt + 8*j)) = 0)
    (challenges : c.coins = Front.coins p (circuitName p (RecordedOpening.cap R p)) I)
    (messages : c.sent = Front.sent p (circuitName p (RecordedOpening.cap R p)) I)
    (hmca : ∀ i, i < p.rounds.length →
      InterleavedLineMca Opening.alphabet (OracleView.roots (p.rounds[i]!).D)
        (p.rounds[i]!).D (roundDim p i) (Opening.msOf p i))
    (binding : ∀ T, Opening.Close p OracleView.roots (Opening.msOf p 0) (oracle p I 0) T →
      ∀ i, i < 2 ^ p.n → T i = c.table i)
    (cells : ∀ row b u, row < 2 ^ R.circuit.k → b < 5 → u < 64 →
      c.table (cellAt row (27 + b) u) = bitE (Cap.fixedCell R.circuit R.hashing row b u))
    (room : CustodyRoom R custodyBookWords) (same : ReceiptAt (r.before receipt) state base)
    {x : CustodyOpening.Site} {ms : List CustodyOpening.Member} {decode : (Nat → Nat) → Trace}
    (site : CustodyOpening.Installed x R) (ev : x.ListEvidence (R.circuit.streams (memWord c.table)) ms)
    (read : CustodyExtraction.Reads R (R.circuit.streams (memWord c.table)) Q x ms decode)
    (bc : BookCfg turbo Q cfg) {st : L2State} (good : Good st) (w : StateIn turbo Q st) (ri : RootIn turbo Q st)
    (under : rootIs (rootOf turbo st) (wordsAt (r.before vault) v3StateRoot))
    {before : Dg} {rs : List Record} {saved : Nat → Dg}
    (ch : Clean.Inbox.Chained st.inbox before rs saved g (A 1))
    (cur : AccountScan.num g (A 1 + (aData + v3ConsumedSeq)) = st.inbox)
    (boundary : Clean.Inbox.BoundaryRecord st.inbox saved g A)
    (queue : let own := Clean.Inbox.portion g A st.inbox rs
             ∀ j (hj : j < own.length), cfg.deposits[st.inbox + j]? = some (depositOf turbo own[j])) :
    let recorded := RecordedOpening.ofLineMca image calls runs load size cols fits statement padding
      challenges messages hmca
    let own := Clean.Inbox.portion g A st.inbox rs
    let S := R.circuit.streams (memWord c.table)
    collisionAt p (RecordedOpening.cap R p) I ∨
    c.Unlucky R ∨ recorded.Hit ∨ x.OpeningSmall S ms ∨ (∃ member ∈ ms, x.BatchSmall S member) ∨
      SettledRun R custodyBookWords c.stmt r vault receipt S ∧
      (frameOf c.stmt).words.map BitVec.toNat = c.stmt ∧
      SettledBy turbo Q (keccakPerm 12) (dgIn c.stmt 4) (dgIn c.stmt 0) (frameOf c.stmt) ∧
      (Broken turbo Q ∨ PrefixConflict turbo (frameOf c.stmt) st.inbox before own ∨
        ∃ (inst : Dg) (here : Word × Word × Word) (ds es : List Crossing) (acts : List (Action Seal)) (st' : L2State),
          SettledActions turbo Q (keccakPerm 12) cfg c.stmt (wordsAt (r.after vault) v3StateRoot) st own inst here ds es acts st' ∧
          AccountScan.num m (A 1 + (aData + v3ConsumedSeq)) = st'.inbox) :=
  settled_ledger_from_calls a hr req s
    (RecordedOpening.ofLineMca image calls runs load size cols fits statement padding challenges messages hmca)
    binding cells room same site ev read bc good w ri under ch cur boundary queue

/-- No recorded opening can be built from the empty sequence of calls. -/
#tooth tooth_no_empty_recording : ∀ {p : Plan} {cap : ByteArray} (image : MachineCalls.Image p cap)
    (I state : Bytes) (base : UInt64), ¬ MachineCalls.Recorded image [] I state base := by
  intro p cap image I state base h
  cases h

#assert_std_axioms tooth_no_empty_recording RecordedOpening.ofLineMca settled_ledger_from_calls_of_lineMca

end SolanaLift.SolanaSquared.Whole
