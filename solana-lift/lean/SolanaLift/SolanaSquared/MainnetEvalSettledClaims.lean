-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SolanaSquared.MainnetEvalSettledLedger
import SolanaLift.Vault.CleanEnqueueChain
import SolanaLift.Vault.CleanClaimPath

/-!
# From a consumed inbox prefix to an exit claimed on Solana

The inbox and consumption premises of settled_ledger are derived from the
journal and the account reads in SettleOnce. The claim may run in another
memory. It must present the same vault key, outbox root and count as the
settled receipt. The claim's siblings and exit are read from its instruction.
-/

namespace SolanaLift.SolanaSquared.Whole
open SolanaLift.Asm SolanaLift.Vault SolanaLift.LastProof Dsig.LastProof.Ext Dsig.Piop
open SolanaLift.Vault.Clean (SettleInput wordsAt v3StateRoot v3ConsumedSeq v3InboxSeq
  obMerkleRoot PaysLamports lamportsOf opClaimExit IsVault)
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

private theorem receipt_word
    (s : SettleOnce d.setup.day d.setup.keccak d.setup.asked d.setup.program d.setup.vaults r vault receipt g m A D l)
    (e : MultiEvidence R c p I state base) (same : ReceiptAt (r.before receipt) state base)
    (i : Nat) (hi : i < 32) :
    wd g (A 2 + (aData + (saidAt + 8 * i))) = some (.ofNat (c.stmt.getD i 0)) := by
  have a := (s.turn.given_ 2 (by decide)).1
  rw [s.receiptAt] at a
  have size := Nat.le_trans s.roots.receiptLen (Nat.le_of_eq a.len_)
  have bound : saidAt + 8 * i + 8 ≤ 448 := by unfold saidAt; omega
  have len : 448 ≤ (r.before receipt).len := Nat.le_trans (by decide) size
  have read := (a.data _ (Nat.le_trans bound len)).trans (same _ bound)
  rw [e.statement, List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left hi, copiedStatement,
    List.getElem?_map, List.getElem?_range (by unfold statementWords; omega), Option.map_some, Option.getD_some,
    UInt64.ofNat_toNat]
  exact read

private theorem receipt_digest
    (s : SettleOnce d.setup.day d.setup.keccak d.setup.asked d.setup.program d.setup.vaults r vault receipt g m A D l)
    (e : MultiEvidence R c p I state base) (same : ReceiptAt (r.before receipt) state base)
    (i : Nat) (hi : i + 4 ≤ 32) :
    Clean.Inbox.digest g (A 2) (saidAt + 8 * i) = dgIn c.stmt i := by
  change _ = dg4 (fun j => .ofNat (c.stmt.getD (i + j) 0))
  apply Life.dg4_congr
  intro j hj
  have w := receipt_word (d := d) s e same (i + j) (by omega)
  rw [Nat.mul_add, ← Nat.add_assoc saidAt, ← Nat.add_assoc aData] at w
  rw [w]; rfl

/-- The cursor moved by exactly the number of records chained into this
settlement, without a wrap at either end. -/
theorem settled_prefix
    (s : SettleOnce d.setup.day d.setup.keccak d.setup.asked d.setup.program d.setup.vaults r vault receipt g m A D l)
    (t : AccountScan.Calls r.runtime) (e : MultiEvidence R c p I state base) (same : ReceiptAt (r.before receipt) state base)
    {start : Nat} {before : Dg} {rs : List Record} {saved : Nat → Dg}
    (ch : Clean.Inbox.Chained start before rs saved g (A 1))
    (cur : AccountScan.num g (A 1 + (aData + v3ConsumedSeq)) = start)
    (boundary : Clean.Inbox.BoundaryRecord start saved g A) :
    let own := Clean.Inbox.portion g A start rs
    own.length < 2 ^ 64 ∧ (frameOf c.stmt).inbox = (if own = [] then Dg.zero else linked keccakF24 before own) ∧
    (frameOf c.stmt).consumedTo = w64 start + w64 own.length ∧
    AccountScan.num m (A 1 + (aData + v3ConsumedSeq)) = start + own.length := by
  obtain ⟨was, to, tip, hw, ht, hp, post, lower, upper⟩ := (s.lamports t).1.2
  rw [AccountScan.num_of hw] at cur
  have num : Clean.Inbox.consumed g A = to.toNat := AccountScan.num_of ht
  have lim := congrArg UInt64.toNat (Option.some.inj (hp.symm.trans ch.tip))
  rw [lit_toNat ch.room] at lim
  obtain ⟨few, len, linked'⟩ := Clean.Inbox.prefix_of_gate ch ((AccountScan.num_of hw).trans cur)
    (by omega) s.inbox boundary (by omega)
  have ib : Clean.Inbox.digest g (A 2) 344 = (frameOf c.stmt).inbox :=
    receipt_digest (d := d) s e same 26 (by decide)
  have endOf : wd g (A 2 + (aData + 376)) = some (.ofNat (c.stmt.getD 30 0)) :=
    receipt_word (d := d) s e same 30 (by decide)
  have word : (frameOf c.stmt).consumedTo = w64 to.toNat := by
    have z := Option.some.inj (endOf.symm.trans ht)
    change (UInt64.ofNat (c.stmt.getD 30 0)).toBitVec = (UInt64.ofNat to.toNat).toBitVec
    rw [z, UInt64.ofNat_toNat]
  refine ⟨few, ib.symm.trans linked', ?_, (AccountScan.num_of post).trans (num.symm.trans len)⟩
  rw [word, ← num, len, w64, w64, w64, BitVec.ofNat_add]

/-- The claim is of this receipt's outbox. This is account continuity across
transactions, independent of the siblings, leaf and amount in the instruction. -/
def SameOutbox (g : GuestMem) (A : Nat → Nat) (u : GuestMem) (B : Nat → Nat) : Prop :=
  keyOf_ u B 0 = Clean.Inbox.digest g (A 2) 136 ∧
  dgOf u (.ofNat (B 1 + (aData + obMerkleRoot))) = Clean.Inbox.digest g (A 2) 264 ∧
  Clean.ClaimPath.count u (B 1) = AccountScan.num g (A 2 + (aData + 296))

/-- The exact exit of the kernel actions at this index, or a collision
between the presented opening and this batch's tree. -/
def PaidAt (H : Comp) (u : GuestMem) (D : Nat) (v : Dg) (es : List Crossing) (acts : List (Action Seal)) : Prop :=
  let i := Clean.ClaimPath.index u D
  let x := Clean.ClaimPath.shown u D
  (∃ y, es[i]? = some y ∧ exitLeaf y = x ∧ (acts.flatMap exitsOf)[i]? = some (y.pays H)) ∨
    Clean.ExitPath.Collision keccakF24 v (es.map exitLeaf) i x (Clean.ClaimPath.sibling u D)

theorem settled_claim
    (a : CleanAssumes d) (hr : r ∈ d.setup.runs) (req : SettleInput r vault receipt)
    (s : SettleOnce d.setup.day d.setup.keccak d.setup.asked d.setup.program d.setup.vaults r vault receipt g m A D l)
    (t : AccountScan.Calls r.runtime)
    (e : MultiEvidence R c p I state base) (room : CustodyRoom R custodyBookWords) (same : ReceiptAt (r.before receipt) state base)
    (bc : BookCfg H Q cfg) {st : L2State} (good : Good st) (w : StateIn H Q st) (ri : RootIn H Q st)
    (under : rootIs (rootOf H st) (wordsAt (r.before vault) v3StateRoot))
    {before : Dg} {rs : List Record} {saved : Nat → Dg}
    (ch : Clean.Inbox.Chained st.inbox before rs saved g (A 1))
    (cur : AccountScan.num g (A 1 + (aData + v3ConsumedSeq)) = st.inbox)
    (boundary : Clean.Inbox.BoundaryRecord st.inbox saved g A)
    (queue : ∀ j (hj : j < rs.length), cfg.deposits[st.inbox + j]? = some (depositOf H rs[j]))
    {S : Runtime} {u₀ u z : GuestMem} {B L : Nat → Nat} {N J len : Nat}
    (T : AccountScan.Calls S) (hash : Hashes S d.setup.keccak) (compat : Clean.ClaimPath.Compatible d.setup.keccak)
    (walk : Began u₀ u N B L J len) (valid : IsVault u (J + len) (B 0))
    (claim : Clean.Dispatched S u z Clean.opClaimExit) (outbox : SameOutbox g A u B) :
    let own := Clean.Inbox.portion g A st.inbox rs
    (PaysLamports u J → lamportsOf z (B 0) + (Clean.ClaimPath.shown u J).amount.toNat = lamportsOf u (B 0)) ∧
    (c.Unlucky R ∨ e.view.Broke ∨ c.Groundless H Q π R ∨ Broken H Q ∨
      (∃ (prev : Dg) (xs : List Record), LinksCollide keccakF24 prev xs before own) ∨
      ∃ (inst : Dg) (ds es : List Crossing) (acts : List (Action Seal)) (st' : L2State),
        Taken H (frameOf c.stmt).ref (w64 st.inbox) own ds ∧
        applyAll cfg (closedBackend H Q π inst) st acts = some st' ∧
        rootIs (rootOf H st') (wordsAt (r.after vault) v3StateRoot) ∧
        Lawful cfg (closedBackend H Q π inst) st acts st' ∧ PaidAt H u J (dgIn c.stmt 0) es acts) := by
  obtain ⟨verified, debit⟩ := Clean.ClaimPath.claim_verified T hash compat walk valid claim
  refine ⟨debit, ?_⟩
  obtain ⟨few, chain, count, -⟩ := settled_prefix (d := d) s t e same ch cur boundary
  have q : ∀ j (hj : j < (Clean.Inbox.portion g A st.inbox rs).length),
      cfg.deposits[st.inbox + j]? = some (depositOf H (Clean.Inbox.portion g A st.inbox rs)[j]) := by
    intro j hj
    unfold Clean.Inbox.portion at hj ⊢
    rw [List.getElem_take]
    exact queue j (by rw [List.length_take] at hj; omega)
  rcases settled_ledger (π := π) a hr req e room same bc good w ri under _ before few chain count q with
    h | h | h | h | h | ⟨inst, here, ds, es, acts, st', _, taken, exits, total, _, paid, run, root, laws⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr (.inl h))))
  refine .inr (.inr (.inr (.inr (.inr ⟨inst, ds, es, acts, st', taken, run, root, laws, ?_⟩))))
  have vk : dgOf u (.ofNat (B 0 + aKey)) = dgIn c.stmt 0 := outbox.1.trans (receipt_digest (d := d) s e same 0 (by decide))
  have rx : dgOf u (.ofNat (B 1 + (aData + obMerkleRoot))) = (frameOf c.stmt).exits :=
    outbox.2.1.trans (receipt_digest (d := d) s e same 16 (by decide))
  have cw : wd g (A 2 + (aData + 296)) = some (.ofNat (c.stmt.getD 20 0)) :=
    receipt_word (d := d) s e same 20 (by decide)
  have size : Clean.ClaimPath.count u (B 1) = (frameOf c.stmt).count.toNat :=
    outbox.2.2.trans (AccountScan.num_of cw)
  rw [vk, rx, exits, size, total] at verified
  have bound : (w64 es.length).toNat ≤ (es.map exitLeaf).length := by
    rw [List.length_map, w64, BitVec.toNat_ofNat]
    exact Nat.mod_le _ _
  rcases Clean.ExitPath.verified_member verified bound with shown | hit
  · rw [List.getElem?_map] at shown
    obtain ⟨y, hy, eq⟩ := Option.map_eq_some_iff.mp shown
    exact .inl ⟨y, hy, eq, by rw [paid, List.getElem?_map, hy]; rfl⟩
  · exact .inr hit

end

#assert_std_axioms settled_prefix settled_claim

end SolanaLift.SolanaSquared.Whole
