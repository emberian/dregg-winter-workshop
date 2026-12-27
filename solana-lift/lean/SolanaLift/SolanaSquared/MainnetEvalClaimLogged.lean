-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SolanaSquared.MainnetEvalClaimHistory
import SolanaLift.Whole.CustodyExtraction

/-!
# A logged claim under the one-batch room's extraction conditions

The claim's walk, transition and dispatch come from its logged opcode.
The caller connects the observed outbox to this settlement. The room
layout, candidate list and trace recovery on its members are still required.
The two counted sets concern this fixed replay. They give no probability
bound for adaptive selection of a transcript.
-/

namespace SolanaLift.SolanaSquared.Whole
open SolanaLift.Asm SolanaLift.Vault SolanaLift.LastProof Dsig.LastProof.Ext Dsig.Piop
open SolanaLift.Vault.Clean (SettleInput wordsAt v3StateRoot v3ConsumedSeq v3InboxSeq
  obMerkleRoot PaysLamports lamportsOf opClaimExit)
open PanZk.Zkvm.SolanaSquared (Action Config L2State applyAll)
open PanZk.Zkvm.SolanaSquared.Book
open Trjitt Trjitt.Sbpf
open PanZk.Zkvm.HiddenSponge (turbo)
open PanZk.Zkvm.SemVmLinks (Trace)
open CustodyOpening (Member Site Installed)
open Dsig.LastProof (memWord)

set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000

section
variable {ι M P : Type} {d : Deployment Ext ι M} {r : Past_} {vault receipt : Dg}
  {R : Room Ext} {c : Check Ext P} {p : Plan} {I state : Bytes} {base : UInt64} {Q : Asked} {cfg : Config}
  {g m : GuestMem} {A : Nat → Nat} {D l : Nat}

theorem settled_claim_logged
    (a : CleanAssumes d) (hr : r ∈ d.setup.runs) (req : SettleInput r vault receipt)
    (s : SettleOnce d.setup.day d.setup.keccak d.setup.asked d.setup.program d.setup.vaults r vault receipt g m A D l)
    (e : MultiEvidence R c p I state base) (room : CustodyRoom R custodyBookWords) (same : ReceiptAt (r.before receipt) state base)
    {x : Site} {ms : List Member} {decode : (Nat → Nat) → Trace}
    (site : Installed x R) (ev : x.ListEvidence (R.circuit.streams (memWord c.table)) ms)
    (read : CustodyExtraction.Reads R (R.circuit.streams (memWord c.table)) Q x ms decode)
    (bc : BookCfg turbo Q cfg) {st : L2State} (good : Good st) (w : StateIn turbo Q st) (ri : RootIn turbo Q st)
    (under : rootIs (rootOf turbo st) (wordsAt (r.before vault) v3StateRoot))
    {before : Dg} {rs : List Record} {saved : Nat → Dg}
    (ch : Clean.Inbox.Chained st.inbox before rs saved g (A 1))
    (cur : AccountScan.num g (A 1 + (aData + v3ConsumedSeq)) = st.inbox)
    (boundary : Clean.Inbox.BoundaryRecord st.inbox saved g A)
    (queue : let own := Clean.Inbox.portion g A st.inbox rs
             ∀ j (hj : j < own.length), cfg.deposits[st.inbox + j]? = some (depositOf turbo own[j]))
    {payment : Past_} (hp : payment ∈ d.setup.runs)
    (opcode : WalkedOpcode payment opClaimExit)
    (linked : ∀ u z N B L J len, Walks payment.runtime payment.input u →
      Began payment.input u N B L J len →
      Turn d.setup.day payment.runtime d.setup.keccak d.setup.program d.setup.vaults d.setup.asked
        payment.before payment.after u z N B J len →
      Clean.Dispatched payment.runtime u z opClaimExit → SameOutbox g A u B) :
    ∃ u z N B L J len, Walks payment.runtime payment.input u ∧
    Began payment.input u N B L J len ∧
    Turn d.setup.day payment.runtime d.setup.keccak d.setup.program d.setup.vaults d.setup.asked
      payment.before payment.after u z N B J len ∧
    Clean.Dispatched payment.runtime u z opClaimExit ∧ SameOutbox g A u B ∧
    (frameOf c.stmt).words.map BitVec.toNat = c.stmt ∧
    ((Clean.ClaimPath.shown u J).recipient ≠ settlerSentinel →
      (Clean.ClaimPath.shown u J).callHash = Dg.zero →
      (Clean.ClaimPath.shown u J).mint = Dg.zero →
      Clean.Credit.NativeCredit u z B (Clean.ClaimPath.shown u J)) ∧
    let own := Clean.Inbox.portion g A st.inbox rs
    (PaysLamports u J → lamportsOf z (B 0) + (Clean.ClaimPath.shown u J).amount.toNat = lamportsOf u (B 0)) ∧
    (c.Unlucky R ∨ e.view.Broke ∨ (x.OpeningSmall (R.circuit.streams (memWord c.table)) ms ∨
        ∃ member ∈ ms, x.BatchSmall (R.circuit.streams (memWord c.table)) member) ∨ Broken turbo Q ∨
      PrefixConflict turbo (frameOf c.stmt) st.inbox before own ∨
      ∃ (inst : Dg) (here : Word × Word × Word) (ds es : List Crossing) (acts : List (Action Seal)) (st' : L2State),
        SettledActions turbo Q (keccakPerm 12) cfg c.stmt (wordsAt (r.after vault) v3StateRoot) st own inst here ds es acts st' ∧
        AccountScan.num m (A 1 + (aData + v3ConsumedSeq)) = st'.inbox ∧
        PaidAt turbo u J (dgIn c.stmt 0) es acts) := by
  obtain ⟨u, z, N, B, L, J, len, walked, began, turn, dispatched⟩ :=
    a.handler_of_opcode hp (op := opClaimExit) (by decide) opcode
  have outbox := linked u z N B L J len walked began turn dispatched
  obtain ⟨credit, debit, result⟩ :=
    settled_claim_at_run (π := keccakPerm 12) a hr req s e room same bc good w ri under ch cur boundary queue
      hp began dispatched outbox
  refine ⟨u, z, N, B, L, J, len, walked, began, turn, dispatched, outbox, e.toMultiExecution.exact_frame,
    credit, debit, ?_⟩
  exact result.imp_right fun r₁ => r₁.imp_right fun r₂ =>
    r₂.imp_left fun bad => bad.counted room site ev read

end

#assert_std_axioms settled_claim_logged

end SolanaLift.SolanaSquared.Whole
