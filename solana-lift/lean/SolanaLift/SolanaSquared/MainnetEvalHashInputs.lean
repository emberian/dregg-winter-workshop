-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Whole.CustodyRuntime
import SolanaLift.Vault.CleanEnqueueRun
import SolanaLift.Vault.CleanClaimPath

/-!
# The inputs to the two custody hash checks

The enqueue handler checks account 1 via the account table. The claim
handler copies the pointer for account 0 to the heap before checking it.
Both check the owner, length and vault name before touching account data.
-/

namespace SolanaLift.Vault.Clean
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit OrderFill

set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1500000

variable {S : Runtime} {g₀ g m : GuestMem} {c D l : Nat} {A L : Nat → Nat}

private theorem checked_vault {u v : GuestMem} {p i n d : Nat} (b : Began g₀ g c A L D l)
    (hi : i < c) (kept : Found g u) (ptr : wd u p = some (.ofNat (A i)))
    (check : (isCleanVault (at_ p)).eval S statements (n + 1) d u = .ok v) :
    IsVault g (D + l) (A i) := by
  have read (o : Nat) (ho : o < 32768) : (w8 (at_ p) o).val u = wd g (A i + o) := by
    rw [w8, ld_at ptr, ofNat_off _ ho]
    apply kept.load b.flat
    have := b.small hi
    left
    rw [lit_toNat (by omega)]
    omega
  obtain ⟨s, own, rest⟩ := all_ok check
  obtain ⟨rfl, owner⟩ := same_words (a := at_ p) (b := pid) (r := 10) (oa := aOwner) (ob := 0) own
  obtain ⟨s, len, name⟩ := all_ok rest
  obtain ⟨hlen, rfl⟩ := must_ok len
  have hname := must_held (r := 12) (t := eq (w8 (at_ p) aData) (.lit (word "SSQVAULT"))) name
  refine ⟨fun j hj => ?_, ?_, ?_⟩
  · obtain ⟨x, left, right⟩ := owner j hj
    rw [read _ (by unfold aOwner; omega)] at left
    have q := b.walked.prog_points
    rw [Nat.zero_add, pid, w8, sees_val kept b.flat (q.sees_ld .b8 (by omega)), q.ld,
      ofNat_off _ (by omega)] at right
    exact ⟨x, left, right⟩
  · obtain ⟨x, hx, e⟩ := eq_held hlen
    cases e
    rwa [read _ (by decide)] at hx
  · obtain ⟨x, hx, e⟩ := eq_held hname
    cases e
    rwa [read _ (by decide)] at hx

/-- The live-vault check of enqueue refers to the second input account. -/
theorem Dispatched.enqueue_vault (r : Dispatched S g m opEnqueue)
    (t : Tidy S) (b : Began g₀ g c A L D l) : IsVault g (D + l) (A 1) := by
  have hi : 1 < c := by have := (r.count b).1; omega
  cases r with
  | enqueue run =>
    have text : Clean.enqueue = Stm.all (Clean.enqueue.list.take 6 ++ Clean.enqueue.list.drop 6) := by decide +kernel
    rw [text] at run
    obtain ⟨u, front, -⟩ := Tail.cut _ _ run
    obtain ⟨v, w, kept, _, check⟩ := atoms_held t (by decide +kernel) b.flat front
      (a := isCleanVault (acct 1)) (by decide +kernel)
    have ptr := b.walked.acct_points hi
    apply checked_vault b hi kept (p := table + 8 * 1) _ check
    rw [← at_val, sees_val kept b.flat ptr.sees, ptr.val]

private def copies := [put cOutbox (acct 1), put cDest (acct 2), put cOpener (acct 3)]

/-- The first account is still the one checked after the other three
account pointers have been written to the claim handler's scratch space. -/
theorem Dispatched.claim_vault (r : Dispatched S g m opClaimExit)
    (t : Tidy S) (b : Began g₀ g c A L D l) : IsVault g (D + l) (A 0) := by
  have hi : 0 < c := by have := (r.count b).1; omega
  cases r with
  | claimExit run =>
    have text : Clean.claimExit = Stm.all (Clean.claimExit.list.take 2 ++
        put cVault (acct 0) :: (copies ++ isCleanVault (at_ cVault) :: Clean.claimExit.list.drop 7)) :=
      by decide +kernel
    rw [text] at run
    obtain ⟨s, pre, rest⟩ := Tail.cut _ _ run
    have k := foot_keeps t _ _ _ [] (by decide +kernel) _ _ b.flat pre
    obtain ⟨u, store, rest⟩ := all_cut (a := put cVault (acct 0))
      (l := copies ++ isCleanVault (at_ cVault) :: Clean.claimExit.list.drop 7) (by decide +kernel) rest
    obtain ⟨x, val, ptr, putV⟩ := put_word (p := cVault) (e := acct 0) (by decide) k.flat store
    have f : Found g s := ⟨[], by simp, k⟩
    have a := b.walked.acct_points hi
    rw [acct, sees_val f b.flat a.sees, a.val] at val
    cases val
    obtain ⟨v, other, tail⟩ := Tail.cut copies _ rest
    have restK := foot_keeps t _ _ _ [(cOutbox, 8), (cDest, 8), (cOpener, 8)] (by decide +kernel)
      _ _ putV.flat other
    obtain ⟨_, check, -⟩ := all_cut (a := isCleanVault (at_ cVault))
      (l := Clean.claimExit.list.drop 7) (by decide +kernel) tail
    have kept : Found g v := Found.trans (Found.trans f ⟨_, by decide +kernel, putV⟩)
      ⟨_, by decide +kernel, restK⟩
    exact checked_vault b hi kept ((restK.wd putV.flat (by decide) (by decide)).trans ptr) check

#assert_std_axioms Dispatched.enqueue_vault Dispatched.claim_vault
end SolanaLift.Vault.Clean

namespace SolanaLift.SolanaSquared.Whole
open SolanaLift.Vault SolanaLift.Vault.Clean Trjitt Trjitt.Sbpf SolanaLift.Asm Kit
open Dsig.Piop

set_option autoImplicit false

/-- Only the opcode byte after the account walk is observed. -/
def WalkedOpcode (r : Past_) (op : Nat) : Prop :=
  ∃ n u, accounts.eval r.runtime Vault.statements (n + 1) 0 r.input = .ok u ∧
    (w1 ixd).val u = some (.ofNat op)

theorem CleanAssumes.handler_of_opcode {E ι M : Type} [LawfulIntegralDomain E]
    {d : Deployment E ι M} {r : Past_} (a : CleanAssumes d) (hr : r ∈ d.setup.runs)
    {op : Nat} (small : op < 256) (read : WalkedOpcode r op) :
    ∃ g m c A L D l, Walks r.runtime r.input g ∧ Began r.input g c A L D l ∧
      Turn d.setup.day r.runtime d.setup.keccak d.setup.program d.setup.vaults d.setup.asked
        r.before r.after g m c A D l ∧ Dispatched r.runtime g m op := by
  obtain ⟨g, m, c, A, L, D, l, tag, w, b, code, _, _, turn, ran, _⟩ :=
    (solana_squared_clean_history a).steps r hr
  refine ⟨g, m, c, A, L, D, l, w, b, turn, ?_⟩
  obtain ⟨_, u, e, byte⟩ := read
  obtain ⟨_, _, _, e', src, _, stored⟩ := w
  cases Stm.eval_one e e'
  rw [at_val] at stored
  have lt : tag < 256 := by cases ran <;> decide
  have same := congrArg UInt64.toNat
    (Option.some.inj (code.symm.trans (stored.trans (src.symm.trans byte))))
  rw [lit_toNat (by omega), lit_toNat (by omega)] at same
  exact same ▸ ran

#assert_std_axioms CleanAssumes.handler_of_opcode
end SolanaLift.SolanaSquared.Whole
