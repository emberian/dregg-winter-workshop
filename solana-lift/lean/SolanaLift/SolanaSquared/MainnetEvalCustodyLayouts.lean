-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SolanaSquared.MainnetEvalSettledClaims
import SolanaLift.Vault.CleanEnqueueRun

/-!
# The layouts used at the custody boundaries

The three hash domains use the same Keccak rate and padding. The byte
implementation need only agree with the word permutation on whole words.
Record and outbox accounts may move in memory between transactions.
-/

namespace SolanaLift.SolanaSquared.Whole
open SolanaLift.Vault Trjitt Trjitt.Sbpf SolanaLift.Asm
open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

/-- Encode whole input words in syscall byte order, before padding. -/
def custodyBytes (ws : List Word) := ws.flatMap fun x => leB 8 ⟨x⟩

/-- Keccak-256 on up to two rate blocks with room for two separate padding
words. The one-block case initializes the capacity words to zero. -/
def custodyDigest (ws : List Word) : Dg :=
  let pad (n : Nat) := ws ++ [padOne] ++ List.replicate (n - ws.length - 2) 0#64 ++ [padEnd]
  if ws.length ≤ 15 then headDg (keccakF24 (pad 17 ++ List.replicate 8 0#64))
  else headDg (twoBlocks keccakF24 (pad 34))

/-- The link really occupies 25 words, the leaf 20, and the node nine.
Neither the batch number nor the uncommitted payload follows the fields. -/
theorem custody_hash_layouts {K : List UInt8 → Nat → UInt64}
    (h : ∀ ws : List Word, ws.length ≤ 32 → ws.length ≠ 16 → K4 K (custodyBytes ws) = custodyDigest ws) :
    Clean.Inbox.Compatible K ∧ Clean.ClaimPath.Compatible K := by
  refine ⟨fun p r => ?_, fun v i x => ?_, fun a b => ?_⟩
  · exact h ([tagLink] ++ p.words ++ r.words) (by change 25 ≤ 32; decide) (by change 25 ≠ 16; decide)
  · have wi : w64 i.toNat = i.toBitVec := congrArg UInt64.toBitVec (show UInt64.ofNat i.toNat = i from UInt64.ofNat_toNat)
    rw [wi]
    exact h ([tagLeaf] ++ v.words ++ [i.toBitVec] ++ x.mint.words ++ [x.amount, x.decimals] ++
      x.recipient.words ++ x.callHash.words) (by change 20 ≤ 32; decide) (by change 20 ≠ 16; decide)
  · exact h ([tagNode] ++ a.words ++ b.words) (by change 9 ≤ 32; decide) (by change 9 ≠ 16; decide)

private theorem digest_like {a b : Acc} (same : a.Like b) {o : Nat} (ho : o + 32 ≤ a.len) :
    Clean.Inbox.digest b.g b.a o = Clean.Inbox.digest a.g a.a o := by
  apply Life.dg4_congr
  intro i hi
  have h := same.data (o + 8*i) (by omega)
  unfold Acc.w dw at h
  rw [← Nat.add_assoc aData] at h
  rw [h]

/-- Archive the actual records. Only a nonempty partial consumption needs
the continuity of the selected record, even if its address has changed. -/
theorem archived_boundary {g : GuestMem} {A : Nat → Nat} {start : Nat} (records : Nat → Acc)
    (kept : ∀ t : UInt64, wd g (A 2 + (aData + 376)) = some t →
      start < t.toNat → wd g (A 1 + (aData + Clean.v3InboxSeq)) ≠ some t →
      let a := records (t.toNat - start - 1)
      200 ≤ a.len ∧ a.Like ⟨g, A 5⟩) :
    Clean.Inbox.BoundaryRecord start (fun j => Clean.Inbox.digest (records j).g (records j).a Clean.inChain) g A := by
  intro t ht h ne _
  obtain ⟨size, same⟩ := kept t ht h ne
  exact digest_like same size

/-- Transport an outbox written from receipt words 16 to 20 to the
claim's account walk. Its claimed bitmap and claimed count are irrelevant. -/
theorem outbox_at_claim {g u : GuestMem} {A B : Nat → Nat} {ob : Acc}
    (key : keyOf_ u B 0 = Clean.Inbox.digest g (A 2) 136)
    (root : Clean.Same32 ob.g ob.a (aData + Clean.obMerkleRoot) g (A 2) (aData + 264))
    (count : ob.w Clean.obExitsCount = wd g (A 2 + (aData + 296)))
    (kept : ∀ o, (8 ≤ o ∧ o + 8 ≤ 40) ∨ o = 72 → (Acc.mk u (B 1)).w o = ob.w o)
    (flat : Flat u) : SameOutbox g A u B := by
  refine ⟨key, ?_, ?_⟩
  · apply Life.dg4_congr
    intro j hj
    obtain ⟨x, hx, hr⟩ := root j hj
    have read := kept (Clean.obMerkleRoot + 8 * j) (.inl (by unfold Clean.obMerkleRoot; omega))
    simp only [Acc.w, dw, ← Nat.add_assoc aData] at read
    rw [ofNat_add, Nat.add_assoc, wAt_load flat (read.trans hx), hr]
    rfl
  · have read := (kept Clean.obExitsCount (.inr rfl)).trans count
    unfold Clean.ClaimPath.count AccountScan.num
    change wd u (B 1 + (aData + Clean.obExitsCount)) = _ at read
    rw [read]

#assert_std_axioms custody_hash_layouts archived_boundary outbox_at_claim

end SolanaLift.SolanaSquared.Whole
