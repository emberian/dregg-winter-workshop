-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.AccountScanSound
import SolanaLift.Vault.OneRuntime

/-!
# A runtime that does what the scan of a handler asks

`Calls` and `OwnersPay` hold of `Chain.run`, the runtime of `OneRuntime`, for any chain and any program. That runtime answers the System program's callers and no others, so the two clauses about a token
program and about return data hold of it because it never answers there.
-/

namespace SolanaLift.Vault.AccountScan
open Trjitt Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit Clean
open PanZk.Zkvm.SolanaSquared.Book (Dg)

set_option autoImplicit false

theorem run_calls (c : Chain) (I : Dg) : Calls (c.run I) where
  tidy := run_tidy
  system := run_system
  token {g g' ix infos metas data n signers k t key a L w} F _ hk T _ _ _ _ _ _ h := by
    obtain ⟨s, t1, t2⟩ := T
    have no : ∀ {M D N len : UInt64}, Asks g (.ofNat ix) M D N len → False := fun is => by
      obtain ⟨s', a1, a2⟩ := is.program
      cases t1 s' a1
      have e := t2 0 (by decide) 0 (by rw [← ofNat_add]; exact a2 0 (by decide))
      simp only [Crossing.tokenKeys, List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl <;> exact absurd e (by decide)
    obtain ⟨-, d⟩ := invoked h
    cases d with
    | transfer is | create is | createFree is | assign is => exact (no is).elim
  result {g g' r} F h := by
    obtain ⟨-, -, h⟩ := run_some h
    cases h

/-- Who pays for an account on that chain is the System program's own (`Plain`). -/
theorem run_owners_pay (c : Chain) (I : Dg) : OwnersPay (c.run I) where
  create {g g' ix infos metas data t p signers k n} F _ T nt np ap s13 sv h _ := by
    obtain ⟨-, d⟩ := invoked h
    cases d with
    | create is two rt rp tag hv hs ho small free known plain =>
      obtain ⟨rfl, rfl, -, -⟩ := is.same T
      cases rp.same np
      exact plain.owner
    | transfer is => exact absurd (is.same T).2.2.2 (by decide)
    | createFree is => exact absurd (is.same T).2.2.1 (by decide)
    | assign is => exact absurd (is.same T).2.2.2 (by decide)
  transfer {g g' ix infos metas data a b signers k n} F _ T na nb ap s2 sv h _ := by
    obtain ⟨-, d⟩ := invoked h
    cases d with
    | transfer is two ra rb tag hv plain =>
      obtain ⟨rfl, rfl, -, -⟩ := is.same T
      cases ra.same na
      exact plain.owner
    | create is => exact absurd (is.same T).2.2.2 (by decide)
    | createFree is => exact absurd (is.same T).2.2.1 (by decide)
    | assign is => exact absurd (is.same T).2.2.1 (by decide)

#assert_std_axioms run_calls run_owners_pay

end SolanaLift.Vault.AccountScan
