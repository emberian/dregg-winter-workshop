-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredAgileEntryCredit
import PanZk.Zkvm.SolanaSquaredBook.Accounts

/-!
# Agile credits on the kernel's account port

The entry publishes two signed words. The kernel leg always carries its
native movement. It carries a second movement only for a nonzero asset id.
The last equivalence states exactly when both published amounts count.
-/

namespace PanZk.Zkvm.SolanaSquared.Agile

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Contract (B comp)
open PanZk.ZkLean.SemVmBook (Block64 Sponge64)
open PanZk.ZkLean.SemVmBookSound (SemSponge)

set_option autoImplicit false

def PortChange (p : Balances) (asset g0 g1 : Word) (d0 d1 : Int) : Prop :=
  let after := adjust p (ofDeltas (deltasOf g0 asset g1))
  (∀ x, net after x = net p x + ((if native = x then d0 else 0) +
    (if asset ≠ native ∧ asset = x then d1 else 0))) ∧
  ((∀ x, net after x = net p x + ((if native = x then d0 else 0) +
    (if asset = x then d1 else 0))) ↔ asset ≠ native ∨ d1 = 0)

/-- Exact signed movements, including withdrawals. -/
theorem port_change (p : Balances) (a g0 g1 : Word) : PortChange p a g0 g1 g0.toInt g1.toInt := by
  have exactNet : ∀ x, net (adjust p (ofDeltas (deltasOf g0 a g1))) x =
      net p x + ((if native = x then g0.toInt else 0) +
        (if a ≠ native ∧ a = x then g1.toInt else 0)) := by
    intro x
    rw [net_adjust]
    by_cases z : a = native
    · by_cases hx : (0#64 : Word) = x <;> simp [deltasOf, ofDeltas, net, z, native, hx] <;> rfl
    · have nz : a ≠ 0#64 := z
      simp [deltasOf, ofDeltas, net, nz, z]
  refine ⟨exactNet, ?_⟩
  constructor
  · intro both
    by_cases z : a = native
    · right
      have e := (exactNet native).symm.trans (both native)
      simp [z] at e
      omega
    · exact .inl z
  · rintro (z | z) x
    · simpa [z] using exactNet x
    · simpa [z] using exactNet x

theorem Credit.port {H : Sponge64} {Q : Block64 → Prop} {mem : Heap} {cs : List Word}
    {ret g0 g1 : Word} {db du dv : Nat} (c : Credit H Q mem cs ret db du dv g0 g1) (p : Balances) :
    PortChange p (B mem 4).a g0 g1 ((db : Int) + du) dv := by
  obtain ⟨_, _, _, _, _, _, _, _, _, h0, h1, _⟩ := c
  have h := port_change p (B mem 4).a g0 g1
  rw [h0, h1] at h
  exact h

/-- For any starting port, use the asset id from the authenticated terms
and the actual movement words from Fund or Deposit. -/
theorem agile_port_credits {H : Sponge64} {mem : Heap} {rec : SRec}
    (sem : BookSem agileBook mem (SemSponge H) rec) (entry : rec.region = 19#64)
    (ok : rec.status = 0#64) (p : Balances) :
    dgAt rec.carry 4 = chain (comp H) (termBlocks mem) ∧
    ((B mem 1).d = 1#64 → PortChange p (B mem 4).a (B mem 9).c 0#64 (B mem 9).c.toNat 0) ∧
    ((B mem 1).d = 2#64 → PortChange p (B mem 4).a (B mem 9).c (B mem 9).d
      (B mem 9).c.toNat (B mem 9).d.toNat) := by
  obtain ⟨_, _, t, fund, deposit⟩ := agile_credits sem entry ok
  refine ⟨t.terms.1, fun h => ?_, fun h => ?_⟩
  · simpa only [Int.natCast_zero, Int.add_zero] using (fund h).port p
  · simpa only [Int.natCast_zero, Int.zero_add] using (deposit h).port p

#assert_std_axioms port_change Credit.port agile_port_credits

end PanZk.Zkvm.SolanaSquared.Agile
