-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SolanaSquared.MainnetEvalArchiveWrites
import SolanaLift.SolanaSquared.MainnetEvalArchiveOutbox

/-!
# The claim that names a settlement's new outbox

Follow the account at index 3 of settlement to index 1 of claim. Identify
the same vault at index 1 of settlement and index 0 of claim. Both runs
are from the same history, possibly separated by other calls to the vault.
-/

namespace SolanaLift.SolanaSquared.Whole.Archive
open Trjitt Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit Clean Clean.Inbox
open PanZk.Zkvm.SolanaSquared.Book (Dg)
open Dsig.LastProof.Ext

set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 300000

/-- Observe allocation and funding at settlement. The outbox's name,
root and exit count are derived from execution. -/
structure Fresh (I : Dg) (r : Past_) : Prop where
  apart : key r 3 ≠ key r 0
  empty : (r.before (key r 3)).len = 0
  owner : (r.after (key r 3)).own I
  size : (r.after (key r 3)).hw aLen = some 344
  paid : 0 < balance (r.after (key r 3))

section
variable {ι M : Type} {d : Deployment Ext ι M} {r claim : Past_} {v receipt : Dg}
  {front mid back : List Past_} {g m : GuestMem} {A : Nat → Nat} {D l : Nat}

private theorem writes_at (a : CleanAssumes d) (hr : r ∈ d.setup.runs) (req : SettleInput r v receipt)
    (s : SettleOnce d.setup.day d.setup.keccak d.setup.asked d.setup.program d.setup.vaults r v receipt g m A D l)
    (fresh : Fresh d.setup.program r) :
    let ob := r.after (key r 3)
    Outbox.Open d.setup.program ob ∧ v = digest g (A 2) 136 ∧
    Same32 ob.g ob.a (aData + obMerkleRoot) g (A 2) (aData + 264) ∧
    ob.w obExitsCount = wd g (A 2 + (aData + 296)) := by
  obtain ⟨u, z, c, B, L, J, len, op, walk, b, tag, _, _, turn, run, _, _, result⟩ :=
    (solana_squared_clean_history a).steps r hr
  obtain ⟨code, keys⟩ := read_page (flat_of_run a.life.life hr) walk b tag run
  obtain ⟨n0, p0, eval, f0, byte, vk, rk⟩ := req
  rw [opcode, page_eq (r := r) eval, byte, Option.getD_some, lit_toNat (by decide)] at code
  subst op
  have seven := List.mem_singleton.mp (show c ∈ [7] from run.counts b)
  subst c
  have v1 : keyOf_ u B 1 = v := by rw [← keys 1 (by decide), key, page_eq (r := r) eval]; exact vk
  have r2 : keyOf_ u B 2 = receipt := by rw [← keys 2 (by decide), key, page_eq (r := r) eval]; exact rk
  have apart : B 3 ≠ B 0 := by
    intro e
    apply fresh.apart
    rw [keys 3 (by decide), keys 0 (by decide)]
    unfold keyOf_
    rw [e]
  have new := turn.after 3 (by decide)
  have old := (turn.given_ 3 (by decide)).1
  rw [← keys 3 (by decide)] at new old
  have empty := old.len_.trans fresh.empty
  have grew : (Acc.mk z (B 3)).len ≠ 0 := by
    rw [← new, Acc.len, fresh.size]
    decide
  have T := a.calls hr
  obtain ⟨magic, root, count⟩ := written_outbox T.tidy T.system b turn.whole run apart empty grew
  have ob : Outbox.Open d.setup.program (r.after (key r 3)) :=
    ⟨fresh.owner, fresh.size, by rw [new]; exact magic, fresh.paid⟩
  have rec1 := (turn.given_ 2 (by decide)).1
  have rec2 := (s.turn.given_ 2 (by decide)).1
  rw [r2] at rec1
  rw [s.receiptAt] at rec2
  have size := (a.settled hr (v := v) (x := receipt) ⟨n0, p0, eval, f0, byte, vk, rk⟩).size
  have read (p : Nat) (hp : p + 8 ≤ receiptMinLen) :
      wd u (B 2 + (aData + p)) = wd g (A 2 + (aData + p)) :=
    (rec1.data p (Nat.le_trans hp size)).trans (rec2.data p (Nat.le_trans hp size)).symm
  have roots := (result rfl).1
  refine ⟨ob, ?_, ?_, ?_⟩
  · rw [← v1]
    apply Life.dg4_congr
    intro j hj
    obtain ⟨x, hx⟩ := turn.whole.there b (i := 1) (o := aKey + 8*j) (by decide)
      (by simp only [aKey, aData, growth]; omega)
    have named := (roots.scope j hj).trans hx
    rw [Nat.add_assoc aData, read _ (by unfold receiptMinLen; omega), ← Nat.add_assoc aData] at named
    rw [ofNat_add, Nat.add_assoc, wAt_load b.flat hx, named]; rfl
  · rw [new]
    intro j hj
    obtain ⟨x, hw, hx⟩ := root j hj
    rw [Nat.add_assoc aData, read _ (by unfold receiptMinLen; omega), ← Nat.add_assoc aData] at hx
    exact ⟨x, hw, hx⟩
  · rw [new]
    exact count.trans (read _ (by decide))

/-- Supply the universally quantified outbox premise of
`settled_claim_logged`. Any successful walk of the logged input must
name these same keys, even if the evaluation fuel is different. -/
theorem linked_outbox (a : CleanAssumes d)
    (slice : d.setup.runs = front ++ claim :: (mid ++ r :: back))
    (req : SettleInput r v receipt)
    (s : SettleOnce d.setup.day d.setup.keccak d.setup.asked d.setup.program d.setup.vaults r v receipt g m A D l)
    (fresh : Fresh d.setup.program r) (live : ∀ t ∈ mid, Outbox.Survives (key r 3) t)
    (op : opcode claim = opClaimExit) (vault : key claim 0 = v) (box : key claim 1 = key r 3) :
    ∀ u z c B L J len, Walks claim.runtime claim.input u →
      Began claim.input u c B L J len →
      Turn d.setup.day claim.runtime d.setup.keccak d.setup.program d.setup.vaults d.setup.asked
        claim.before claim.after u z c B J len →
      Dispatched claim.runtime u z opClaimExit → SameOutbox g A u B := by
  have hr : r ∈ d.setup.runs := by rw [slice]; simp
  have hc : claim ∈ d.setup.runs := by rw [slice]; simp
  obtain ⟨opened, scope, root, count⟩ := writes_at a hr req s fresh
  have kept := Outbox.outbox_at a slice opened live
  intro u z c B L J len walk b turn run
  have tag : wd u tagAt = some (.ofNat opClaimExit) := by
    obtain ⟨_, _, _, eval, src, _, stored⟩ := walk
    rw [opcode, page_eq (r := claim) eval, src, Option.getD_some] at op
    rw [← op, UInt64.ofNat_toNat]
    rw [at_val] at stored
    exact stored
  have keys := (read_page (flat_of_run a.life.life hc) walk b tag run).2
  have h1 : 1 < c := by have := (run.count b).1; omega
  rw [keys 0 (by omega)] at vault
  rw [keys 1 h1] at box
  have now := (turn.given_ 1 h1).1
  rw [box] at now
  refine outbox_at_claim (ob := r.after (key r 3)) (vault.trans scope) root count ?_ b.flat
  intro o ho
  have h : o + 8 ≤ obClaimedCount := by unfold obClaimedCount; omega
  exact (now.data o (Nat.le_trans h (by rw [kept.live.size]; decide))).trans (kept.data o h)

/-- The same outbox for a later dispatched claim. The claim's own
`Turn` and account walk are returned for use by `settled_claim`. -/
theorem same_outbox (a : CleanAssumes d)
    (slice : d.setup.runs = front ++ claim :: (mid ++ r :: back))
    (req : SettleInput r v receipt)
    (s : SettleOnce d.setup.day d.setup.keccak d.setup.asked d.setup.program d.setup.vaults r v receipt g m A D l)
    (fresh : Fresh d.setup.program r) (live : ∀ t ∈ mid, Outbox.Survives (key r 3) t)
    (op : opcode claim = opClaimExit) (vault : key claim 0 = v) (box : key claim 1 = key r 3) :
    ∃ u z c B L J len, Walks claim.runtime claim.input u ∧ Began claim.input u c B L J len ∧
      Turn d.setup.day claim.runtime d.setup.keccak d.setup.program d.setup.vaults d.setup.asked
        claim.before claim.after u z c B J len ∧ Dispatched claim.runtime u z opClaimExit ∧
      keyOf_ u B 0 = v ∧ keyOf_ u B 1 = key r 3 ∧ SameOutbox g A u B := by
  have hc : claim ∈ d.setup.runs := by rw [slice]; simp
  have linked := linked_outbox a slice req s fresh live op vault box
  obtain ⟨u, z, c, B, L, J, len, o, walk, b, tag, _, _, turn, run, _⟩ :=
    (solana_squared_clean_history a).steps claim hc
  obtain ⟨code, keys⟩ := read_page (flat_of_run a.life.life hc) walk b tag run
  rw [code] at op
  rw [op] at run
  have h1 : 1 < c := by have := (run.count b).1; omega
  rw [keys 0 (by omega)] at vault
  rw [keys 1 h1] at box
  exact ⟨u, z, c, B, L, J, len, walk, b, turn, run, vault, box,
    linked u z c B L J len walk b turn run⟩

end
#assert_std_axioms linked_outbox same_outbox
end SolanaLift.SolanaSquared.Whole.Archive
