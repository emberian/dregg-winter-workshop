-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SolanaSquared.MainnetEvalHashAgreement
import SolanaLift.SolanaSquared.MainnetEvalCreditNative

/-!
# A claim with the recorded runtime

For a claim dispatch in the same deployment, the recorded runtime supplies
the call and hash contracts. A direct lamport payment reaches its destination
even in the exceptional cases of the proof. SameOutbox is still needed to
identify the payment with this batch. A caller following account history
identifies the walk and dispatch from the logged opcode.
-/

namespace SolanaLift.SolanaSquared.Whole
open SolanaLift.Asm SolanaLift.Vault SolanaLift.LastProof Dsig.LastProof.Ext Dsig.Piop
open SolanaLift.Vault.Clean (SettleInput wordsAt v3StateRoot v3ConsumedSeq v3InboxSeq
  obMerkleRoot PaysLamports lamportsOf opClaimExit)
open PanZk.Zkvm.SolanaSquared (Action Config L2State applyAll)
open PanZk.Zkvm.SolanaSquared.Book
open Trjitt Trjitt.Sbpf

set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000

section
variable {ι M P : Type} {d : Deployment Ext ι M} {r : Past_} {vault receipt : Dg}
  {R : Room Ext} {c : Check Ext P} {p : Plan} {I state : Bytes} {base : UInt64} {H : Comp} {Q : Asked} {π : Permutation} {cfg : Config}
  {g m : GuestMem} {A : Nat → Nat} {D l : Nat}

theorem settled_claim_at_run
    (a : CleanAssumes d) (hr : r ∈ d.setup.runs) (req : SettleInput r vault receipt)
    (s : SettleOnce d.setup.day d.setup.keccak d.setup.asked d.setup.program d.setup.vaults r vault receipt g m A D l)
    (e : MultiEvidence R c p I state base) (room : CustodyRoom R custodyBookWords) (same : ReceiptAt (r.before receipt) state base)
    (bc : BookCfg H Q cfg) {st : L2State} (good : Good st) (w : StateIn H Q st) (ri : RootIn H Q st)
    (under : rootIs (rootOf H st) (wordsAt (r.before vault) v3StateRoot))
    {before : Dg} {rs : List Record} {saved : Nat → Dg}
    (ch : Clean.Inbox.Chained st.inbox before rs saved g (A 1))
    (cur : AccountScan.num g (A 1 + (aData + v3ConsumedSeq)) = st.inbox)
    (boundary : Clean.Inbox.BoundaryRecord st.inbox saved g A)
    (queue : let own := Clean.Inbox.portion g A st.inbox rs
             ∀ j (hj : j < own.length), cfg.deposits[st.inbox + j]? = some (depositOf H own[j]))
    {payment : Past_} {u z : GuestMem} {B L : Nat → Nat} {N J len : Nat}
    (hp : payment ∈ d.setup.runs) (walk : Began payment.input u N B L J len)
    (claim : Clean.Dispatched payment.runtime u z Clean.opClaimExit) (outbox : SameOutbox g A u B) :
    ((Clean.ClaimPath.shown u J).recipient ≠ settlerSentinel →
      (Clean.ClaimPath.shown u J).callHash = Dg.zero →
      (Clean.ClaimPath.shown u J).mint = Dg.zero →
      Clean.Credit.NativeCredit u z B (Clean.ClaimPath.shown u J)) ∧
    let own := Clean.Inbox.portion g A st.inbox rs
    (PaysLamports u J → lamportsOf z (B 0) + (Clean.ClaimPath.shown u J).amount.toNat = lamportsOf u (B 0)) ∧
    (c.Unlucky R ∨ e.view.Broke ∨ c.Groundless H Q π R ∨ Broken H Q ∨
      PrefixConflict H (frameOf c.stmt) st.inbox before own ∨
      ∃ (inst : Dg) (here : Word × Word × Word) (ds es : List Crossing) (acts : List (Action Seal)) (st' : L2State),
        SettledActions H Q π cfg c.stmt (wordsAt (r.after vault) v3StateRoot) st own inst here ds es acts st' ∧
        AccountScan.num m (A 1 + (aData + v3ConsumedSeq)) = st'.inbox ∧
        PaidAt H u J (dgIn c.stmt 0) es acts) := by
  have calls := a.calls hp
  exact ⟨Clean.Credit.claim_native calls walk (claim.claim_vault calls.tidy.tidy walk) claim,
    settled_claim (π := π) a hr req s e room same bc good w ri under ch cur boundary queue calls
      (deployment_hashes (d := d) hp) custody_compatible.2 walk claim outbox⟩

end

#assert_std_axioms settled_claim_at_run

end SolanaLift.SolanaSquared.Whole
