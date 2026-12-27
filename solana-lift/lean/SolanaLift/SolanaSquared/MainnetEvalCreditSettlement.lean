-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SolanaSquared.MainnetEvalClaimHistory
import SolanaLift.SolanaSquared.MainnetEvalCreditInputs

/-!
# Settled exit credit at a recorded vault invocation

The claim's walk, handler, outbox opening, token transfer and account
write-back refer to one event. The credit holds independently of proof
exceptions. Given continuity of the settlement outbox, the ledger case
identifies the credited asset, amount and authority with the indexed
exit, subject to the same path-collision alternative as PaidAt.
-/

namespace SolanaLift.SolanaSquared.Whole
open SolanaLift.Vault SolanaLift.LastProof Dsig.LastProof.Ext Dsig.Piop
open SolanaLift.Vault.Clean (SettleInput wordsAt v3StateRoot v3ConsumedSeq obMerkleRoot opClaimExit)
open SolanaLift.Vault.Clean.Credit (Classic Destination)
open SolanaLift.Vault.Clean.ClaimPath (shown index count sibling)
open PanZk.Zkvm.SolanaSquared (Action Config L2State)
open PanZk.Zkvm.SolanaSquared.Book
open Trjitt.Sbpf

set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

theorem settled_credit_at_run {ι M P : Type} {d : Deployment Ext ι M} {r : Past_} {vault receipt : Dg}
    {R : Room Ext} {c : Check Ext P} {p : Plan} {I state : Bytes} {base : UInt64}
    {H : Comp} {Q : Asked} {π : Permutation} {cfg : Config}
    {g m : GuestMem} {A : Nat → Nat} {D l : Nat}
    (a : CleanAssumes d) (hr : r ∈ d.setup.runs) (req : SettleInput r vault receipt)
    (s : SettleOnce d.setup.day d.setup.keccak d.setup.asked d.setup.program d.setup.vaults
      r vault receipt g m A D l)
    (e : MultiEvidence R c p I state base) (room : CustodyRoom R custodyBookWords)
    (same : ReceiptAt (r.before receipt) state base)
    (bc : BookCfg H Q cfg) {st : L2State} (good : Good st) (w : StateIn H Q st) (ri : RootIn H Q st)
    (under : rootIs (rootOf H st) (wordsAt (r.before vault) v3StateRoot))
    {before : Dg} {rs : List Record} {saved : Nat → Dg}
    (ch : Clean.Inbox.Chained st.inbox before rs saved g (A 1))
    (cur : AccountScan.num g (A 1 + (aData + v3ConsumedSeq)) = st.inbox)
    (boundary : Clean.Inbox.BoundaryRecord st.inbox saved g A)
    (queue : let own := Clean.Inbox.portion g A st.inbox rs
             ∀ j (hj : j < own.length), cfg.deposits[st.inbox + j]? = some (depositOf H own[j]))
    {x : Ran.Event} {elf : ByteArray} (hx : x ∈ d.history) (op : WalkedOpcode x.past opClaimExit)
    (checked : Ran.Credit.ownerCheck x.course elf = true) :
    ∃ u z N B L J len, Began x.past.input u N B L J len ∧
      Turn d.setup.day x.course.runtime d.setup.keccak d.setup.program d.setup.vaults
        d.setup.asked x.past.before x.past.after u z N B J len ∧
      Clean.Dispatched x.course.runtime u z opClaimExit ∧
      Clean.ExitPath.Verified keccakF24 (keyOf_ u B 0) (dgOf u (.ofNat (B 1 + (aData + obMerkleRoot))))
        (count u (B 1)) (index u J) (shown u J) (sibling u J) ∧
      (Classic u B → DirectToken (shown u J) →
        let k := Ran.keyOfDg (keyOf_ u B 2)
        N = 8 ∧ Destination u B (shown u J) ∧ Ran.Credit.Reached x.course (shown u J) ∧
        TokenCredit (Ran.look x.course.table x.bank k) (Ran.look x.course.done.txn x.bank k) (shown u J) ∧
        (SameOutbox g A u B →
          let own := Clean.Inbox.portion g A st.inbox rs
          c.Unlucky R ∨ e.view.Broke ∨ c.Groundless H Q π R ∨ Broken H Q ∨
            PrefixConflict H (frameOf c.stmt) st.inbox before own ∨
            ∃ (inst : Dg) (here : Word × Word × Word) (ds es : List Crossing)
              (acts : List (Action Seal)) (st' : L2State),
              SettledActions H Q π cfg c.stmt (wordsAt (r.after vault) v3StateRoot) st own inst here ds es acts st' ∧
              AccountScan.num m (A 1 + (aData + v3ConsumedSeq)) = st'.inbox ∧
              PaidAt H u J (dgIn c.stmt 0) es acts ∧ TokenAt H u z B J (dgIn c.stmt 0) es acts)) := by
  obtain ⟨u,z,N,B,L,J,len,walk,turn,claim,path,token⟩ := a.checked_credit hx op checked
  refine ⟨u,z,N,B,L,J,len,walk,turn,claim,path,?_⟩
  intro classic kind
  obtain ⟨count',dest,reached,credit,identify⟩ := token classic kind
  refine ⟨count',dest,reached,credit,?_⟩
  intro outbox
  have hp : x.past ∈ d.setup.runs := List.mem_map.mpr ⟨x,hx,rfl⟩
  have batch := (settled_claim_at_run (π := π) a hr req s e room same bc good w ri under ch
    cur boundary queue hp walk claim outbox).2.2
  refine Or.imp_right (Or.imp_right (Or.imp_right (Or.imp_right (Or.imp_right ?_)))) batch
  rintro ⟨inst,here,ds,es,acts,st',actions,cursor,paid⟩
  exact ⟨inst,here,ds,es,acts,st',actions,cursor,paid,identify paid⟩

#assert_std_axioms settled_credit_at_run
end SolanaLift.SolanaSquared.Whole
