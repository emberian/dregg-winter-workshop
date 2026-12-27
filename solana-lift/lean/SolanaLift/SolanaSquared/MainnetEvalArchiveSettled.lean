-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SolanaSquared.MainnetEvalArchiveClaim
import SolanaLift.SolanaSquared.MainnetEvalArchivePrefix
import SolanaLift.SolanaSquared.MainnetEvalClaimHistory

/-!
# A settlement and its later claim from one deployment history

All observations are of logged calls, their account headers, checkpoint
and receipt, and the verifier and ledger inputs. In particular the caller
does not provide guest layouts, dispatches, the journal, a boundary link,
or a match between the outbox contents and receipt.
-/

namespace SolanaLift.SolanaSquared.Whole.Archive
open SolanaLift.Asm SolanaLift.Vault SolanaLift.LastProof Dsig.LastProof.Ext Dsig.Piop
open SolanaLift.Vault.Clean
open PanZk.Zkvm.SolanaSquared (Action Config L2State)
open PanZk.Zkvm.SolanaSquared.Book
open Trjitt Trjitt.Sbpf

set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 300000

section
variable {ι M P : Type} {d : Deployment Ext ι M} {r anchor payment : Past_} {v receipt : Dg}
  {front gap mid back : List Past_} {seq : UInt64}
  {R : Room Ext} {c : Check Ext P} {p : Plan} {I state : Bytes} {base : UInt64}
  {H : Comp} {Q : Asked} {π : Permutation} {cfg : Config}

/-- Retain the walk and all seven input keys alongside the settlement.
In particular, account 5 is the one in this run's original input table. -/
theorem settlement_at (a : CleanAssumes d) (hr : r ∈ d.setup.runs) (req : SettleInput r v receipt) :
    ∃ g m A L D l, Walks r.runtime r.input g ∧ Began r.input g 7 A L D l ∧
      Dispatched r.runtime g m opSettle ∧ (∀ i, i < 7 → key r i = keyOf_ g A i) ∧
      SettleOnce d.setup.day d.setup.keccak d.setup.asked d.setup.program d.setup.vaults r v receipt g m A D l := by
  obtain ⟨g, m, n, A, L, D, l, op, walk, b, tag, _, _, turn, run, _, _, result⟩ :=
    (solana_squared_clean_history a).steps r hr
  obtain ⟨code, keys⟩ := read_page (flat_of_run a.life.life hr) walk b tag run
  obtain ⟨_, _, eval, _, byte, vk, rk⟩ := req
  rw [opcode, page_eq (r := r) eval, byte, Option.getD_some, lit_toNat (by decide)] at code
  subst op
  have seven := List.mem_singleton.mp (show n ∈ [7] from run.counts b)
  subst n
  have v1 : keyOf_ g A 1 = v := by rw [← keys 1 (by decide), key, page_eq (r := r) eval]; exact vk
  have r2 : keyOf_ g A 2 = receipt := by rw [← keys 2 (by decide), key, page_eq (r := r) eval]; exact rk
  obtain ⟨roots, pin, _⟩ := result rfl
  have T := a.calls hr
  have act := id run
  refine ⟨g, m, A, L, D, l, walk, b, run, keys, ?_⟩
  cases run with
  | settle e =>
    have valid := settled_is_vault T.tidy T.system b e
    refine ⟨turn, v1, r2, valid, roots, pin,
      (settled_committee T.tidy T.system (deployment_hashes (d := d) hr) b e).2,
      settled_inbox T.tidy T.system b e, fun calls => ?_⟩
    obtain ⟨inc, cur, -, -⟩ := clean_vault_settle_advances calls b act valid
    exact ⟨⟨inc, cur⟩, (clean_vault_sol_reserve_accounting_sound calls b act (i := 1) (by decide) valid).settle rfl rfl⟩

def amountTaken (x : Acc) := ((x.w 376).getD 0).toNat

/-- The ledger queue need agree only on the part consumed at this settlement. -/
def batch (xs : List Record) (start pos : Nat) (rcpt : Acc) :=
  (xs.drop (pos - start)).take (amountTaken rcpt - pos)

theorem archived_claim
    (a : CleanAssumes d)
    (slice : d.setup.runs = front ++ payment :: (gap ++ r :: (mid ++ anchor :: back)))
    (seed : Checkpoint d.setup.program (anchor.after v) seq)
    (req : SettleInput r v receipt)
    (e : MultiEvidence R c p I state base) (room : CustodyRoom R custodyBookWords)
    (same : ReceiptAt (r.before receipt) state base)
    (bc : BookCfg H Q cfg) {st : L2State} (good : Good st) (w : StateIn H Q st) (ri : RootIn H Q st)
    (under : rootIs (rootOf H st) (wordsAt (r.before v) v3StateRoot))
    (atStart : cursor (r.before v) = st.inbox)
    (which : ∀ t : UInt64, (r.before receipt).w 376 = some t →
      st.inbox < t.toNat → (r.before v).w v3InboxSeq ≠ some t →
      Selected d.setup.program v (key r 5) mid)
    (queue : let own := batch (records (posts v mid)) seq.toNat st.inbox (r.before receipt)
             ∀ j (hj : j < own.length), cfg.deposits[st.inbox + j]? = some (depositOf H own[j]))
    (fresh : Fresh d.setup.program r) (live : ∀ t ∈ gap, Outbox.Survives (key r 3) t)
    (op : opcode payment = opClaimExit) (vault : key payment 0 = v) (box : key payment 1 = key r 3) :
    let xs := records (posts v mid)
    let before := Clean.Inbox.chainAt (priorLink (anchor.after v)) xs (st.inbox - seq.toNat)
    let own := batch xs seq.toNat st.inbox (r.before receipt)
    ∃ g m A L D l u z B L' N J len,
      Walks r.runtime r.input g ∧ Began r.input g 7 A L D l ∧ Dispatched r.runtime g m opSettle ∧
      SettleOnce d.setup.day d.setup.keccak d.setup.asked d.setup.program d.setup.vaults r v receipt g m A D l ∧
      Walks payment.runtime payment.input u ∧ Began payment.input u N B L' J len ∧
      Turn d.setup.day payment.runtime d.setup.keccak d.setup.program d.setup.vaults d.setup.asked
        payment.before payment.after u z N B J len ∧ Dispatched payment.runtime u z opClaimExit ∧
      keyOf_ u B 0 = v ∧ keyOf_ u B 1 = key r 3 ∧ SameOutbox g A u B ∧
      ((Clean.ClaimPath.shown u J).recipient ≠ settlerSentinel →
        (Clean.ClaimPath.shown u J).callHash = Dg.zero →
        (Clean.ClaimPath.shown u J).mint = Dg.zero →
        Clean.Credit.NativeCredit u z B (Clean.ClaimPath.shown u J)) ∧
      (PaysLamports u J → lamportsOf z (B 0) + (Clean.ClaimPath.shown u J).amount.toNat = lamportsOf u (B 0)) ∧
      (c.Unlucky R ∨ e.view.Broke ∨ c.Groundless H Q π R ∨ Broken H Q ∨
        PrefixConflict H (frameOf c.stmt) st.inbox before own ∨
        ∃ (inst : Dg) (here : Word × Word × Word) (ds es : List Crossing) (acts : List (Action Seal)) (st' : L2State),
          SettledActions H Q π cfg c.stmt (wordsAt (r.after v) v3StateRoot) st own inst here ds es acts st' ∧
          AccountScan.num m (A 1 + (aData + v3ConsumedSeq)) = st'.inbox ∧
          PaidAt H u J (dgIn c.stmt 0) es acts) := by
  have hr : r ∈ d.setup.runs := by rw [slice]; simp
  have hp : payment ∈ d.setup.runs := by rw [slice]; simp
  obtain ⟨g, m, A, L, D, l, walked, b, run, keys, s⟩ := settlement_at a hr req
  obtain ⟨u, z, N, B, L', J, len, walk, b', turn, claim, vk, ok, outbox⟩ :=
    same_outbox a slice req s fresh live op vault box
  have past : d.setup.runs = (front ++ payment :: gap) ++ r :: (mid ++ anchor :: back) := by
    rw [slice, List.append_assoc, List.cons_append]
  have v0 := (s.turn.given_ 1 (by decide)).1
  have rc := (s.turn.given_ 2 (by decide)).1
  rw [s.vaultAt] at v0
  rw [s.receiptAt] at rc
  have stl := a.settled hr req
  have cur : AccountScan.num g (A 1 + (aData + v3ConsumedSeq)) = st.inbox :=
    (congrArg (fun x : Option UInt64 => (x.getD 0).toNat)
      (v0.data v3ConsumedSeq (by rw [stl.length]; decide))).trans atStart
  have read : wd g (A 2 + (aData + 376)) = (r.before receipt).w 376 :=
    rc.data _ (Nat.le_trans (by decide : 376 + 8 ≤ receiptMinLen) stl.size)
  have selected : Selection d.setup.program v mid st.inbox g A := by
    intro t ht lt ne
    rw [← keys 5 (by decide)]
    exact which t (read.symm.trans ht) lt (fun h =>
      ne ((v0.data v3InboxSeq (by rw [stl.length]; decide)).trans h))
  obtain ⟨ch, boundary⟩ := archived a past seed s cur selected
  have eq : Clean.Inbox.portion g A st.inbox ((records (posts v mid)).drop (st.inbox - seq.toNat)) =
      batch (records (posts v mid)) seq.toNat st.inbox (r.before receipt) := by
    unfold Clean.Inbox.portion Clean.Inbox.consumed AccountScan.num batch amountTaken
    rw [read]
  have q := queue
  dsimp only at q
  rw [← eq] at q
  have result := settled_claim_at_run (π := π) a hr req s e room same bc good w ri under ch cur boundary q hp b' claim outbox
  dsimp only at result
  rw [eq] at result
  exact ⟨g, m, A, L, D, l, u, z, B, L', N, J, len, walked, b, run, s, walk, b', turn, claim, vk, ok, outbox, result⟩

end
#assert_std_axioms settlement_at archived_claim
end SolanaLift.SolanaSquared.Whole.Archive
