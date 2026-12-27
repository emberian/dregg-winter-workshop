-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SolanaSquared.MainnetEvalArchiveRecord

/-!
# Consuming a prefix of the actual enqueue history

Earlier settlements may have advanced the cursor partway through the
journal. Retain their link as the starting digest of the next interval.
-/

namespace SolanaLift.SolanaSquared.Whole.Archive
open Trjitt Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Clean Clean.Inbox
open SolanaLift.LastProof Dsig.LastProof.Ext Dsig.Piop
open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 300000

theorem remaining {start pos : Nat} {before : Dg} {rs : List Record} {links : Nat → Dg}
    {g : GuestMem} {v : Nat} (ch : Chained start before rs links g v)
    (lo : start ≤ pos) (hi : pos ≤ start + rs.length) :
    Chained pos (chainAt before rs (pos - start)) (rs.drop (pos - start))
      (fun j => links (pos - start + j)) g v := by
  have len : pos + (rs.drop (pos - start)).length = start + rs.length := by
    rw [List.length_drop]; omega
  refine ⟨len.symm ▸ ch.room, ?_, ?_, ?_⟩
  · rw [len]; exact ch.tip
  · rw [chainAt, ← linked_append, List.take_append_drop]
    exact ch.last
  · intro k hk
    rw [List.length_drop] at hk
    rw [ch.history _ (by omega), chainAt, chainAt, chainAt, Nat.add_assoc, List.take_add, linked_append]

section
variable {ι M P : Type} {d : Deployment Ext ι M} {r anchor : Past_} {v receipt : Dg}
  {front mid back : List Past_} {seq : UInt64} {g m : GuestMem} {A : Nat → Nat} {D l : Nat}
  {R : Room Ext} {c : Check Ext P} {p : Plan} {I state : Bytes} {base : UInt64}

/-- The starting index used by the ledger is checked against the settlement's
walk. The chain, its saved links and the partial boundary follow from history. -/
theorem archived {pos : Nat} (a : CleanAssumes d)
    (slice : d.setup.runs = front ++ r :: (mid ++ anchor :: back))
    (seed : Checkpoint d.setup.program (anchor.after v) seq)
    (s : SettleOnce d.setup.day d.setup.keccak d.setup.asked d.setup.program d.setup.vaults r v receipt g m A D l)
    (cur : AccountScan.num g (A 1 + (aData + v3ConsumedSeq)) = pos)
    (which : Selection d.setup.program v mid pos g A) :
    let rs := records (posts v mid)
    let k := pos - seq.toNat
    let prior := chainAt (priorLink (anchor.after v)) rs k
    let links := fun j => saved (posts v mid) (k + j)
    Chained pos prior (rs.drop k) links g (A 1) ∧ BoundaryRecord pos links g A := by
  have hist := journal_at a slice seed s
  have lo : seq.toNat ≤ pos := by rw [← cur]; exact hist.floor
  obtain ⟨was, to, tip, hw, _, hp, _, lower, upper⟩ := (s.lamports (a.calls (r := r) (by rw [slice]; simp))).1.2
  have endAt := congrArg UInt64.toNat (Option.some.inj (hp.symm.trans hist.ch.tip))
  rw [lit_toNat hist.ch.room] at endAt
  rw [AccountScan.num_of hw] at cur
  exact ⟨remaining hist.ch lo (by omega), boundary_at a slice s hist lo which⟩

/-- What the receipt consumed, down to the accounts returned by the actual
enqueues. There is no chain, saved link or data continuity premise. -/
theorem archived_prefix (a : CleanAssumes d)
    (slice : d.setup.runs = front ++ r :: (mid ++ anchor :: back))
    (seed : Checkpoint d.setup.program (anchor.after v) seq)
    (s : SettleOnce d.setup.day d.setup.keccak d.setup.asked d.setup.program d.setup.vaults r v receipt g m A D l)
    (e : MultiEvidence R c p I state base) (same : ReceiptAt (r.before receipt) state base)
    (which : Selection d.setup.program v mid (cursor ⟨g, A 1⟩) g A) :
    let pos := cursor ⟨g, A 1⟩
    let rs := records (posts v mid)
    let prior := chainAt (priorLink (anchor.after v)) rs (pos - seq.toNat)
    let own := portion g A pos (rs.drop (pos - seq.toNat))
    own.length < 2 ^ 64 ∧ (frameOf c.stmt).inbox = (if own = [] then Dg.zero else linked keccakF24 prior own) ∧
    (frameOf c.stmt).consumedTo = w64 pos + w64 own.length ∧
    AccountScan.num m (A 1 + (aData + v3ConsumedSeq)) = pos + own.length := by
  obtain ⟨ch, boundary⟩ := archived a slice seed s rfl which
  exact settled_prefix (d := d) s (a.calls (r := r) (by rw [slice]; simp)) e same ch rfl boundary

end
#assert_std_axioms remaining archived archived_prefix
end SolanaLift.SolanaSquared.Whole.Archive
