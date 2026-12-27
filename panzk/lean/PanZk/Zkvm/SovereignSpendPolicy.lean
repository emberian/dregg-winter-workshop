-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tooth
import PanZk.ZkLean.VaultFloor
import PanZk.Zkvm.SovereignSpend

/-!
# Spending statements for a reflected agent registration

`agent::brain::caps::SpendPolicy` pins a monomorphic statement former
with the four arguments of `BudgetFits`. Use `VaultFloor.Bits` for
digests and numbers. The receiver writes every bit, including leading
zeros, and rejects duplicate assets. A deployment can specialize `Covers`
to its own reviewed spending relation and name that definition as its former.

The example statement concerns the full range of first payments in
`agent_budget` at the initial balance of `examples/agent_rv64.rs`.
It proves capacity for the range. It makes no assertion about ELF
semantics. Receivers continue to check actual acts with `spend64`.
-/
namespace PanZk.Zkvm.SolanaSquared.Sovereign.SpendPolicy

open PanZk.ZkLean.VaultFloor (Bits num add_eq)
set_option autoImplicit false

inductive Caps where
  | nil
  | cons (asset reserve cap : Bits) (tail : Caps)

/-- Fixed width, least significant bit first, as in the receiver. -/
def bits : Nat → Nat → Bits
  | 0, _ => .nil
  | w+1, n =>
    if n % 2 = 0 then .b0 (bits w (n / 2)) else .b1 (bits w (n / 2))

theorem num_bits (w n : Nat) (fits : n < 2 ^ w) : num (bits w n) = n := by
  induction w generalizing n with
  | zero =>
    change 0 = n
    simp only [Nat.pow_zero] at fits
    omega
  | succ w ih =>
    rw [Nat.pow_succ] at fits
    have half := ih (n / 2) (by omega)
    rw [bits]
    split
    · change PanZk.ZkLean.VkRefinement.add (num (bits w (n / 2))) (num (bits w (n / 2))) = n
      rw [half, add_eq]
      omega
    · change Nat.succ (PanZk.ZkLean.VkRefinement.add (num (bits w (n / 2))) (num (bits w (n / 2)))) = n
      rw [half, add_eq]
      omega

/-- Missing assets are refused. The first row for the asset decides. -/
def Pays (asset spent proposed budget : Nat) : Caps → Prop
  | .nil => False
  | .cons a r c more =>
    if num a = asset then SpendOk spent proposed (num c) budget (num r)
    else Pays asset spent proposed budget more

theorem pays_word (a e p m f r : UInt64) (more : Caps) :
    Pays a.toNat e.toNat p.toNat f.toNat
      (.cons (bits 64 a.toNat) (bits 64 r.toNat) (bits 64 m.toNat) more) ↔
    spend64 e p m f r = 0 := by
  rw [Pays, num_bits 64 _ a.toNat_lt, ite_eq_left rfl, num_bits 64 _ m.toNat_lt,
      num_bits 64 _ r.toNat_lt, spend64_iff]

/-- A deployment describes which proposals are possible for the named
brain, terms and epoch length, at a given asset, meter and free balance. -/
def Covers (proposes : Bits → Bits → Nat → Nat → Nat → Nat → Nat → Prop)
    (brain terms epoch : Bits) (rows : Caps) : Prop :=
  ∀ asset spent proposed budget,
    proposes brain terms (num epoch) asset spent proposed budget →
    Pays asset spent proposed budget rows

/-- All sixteen initial payments fit, for an epoch of 100 slots. The
statement about the schedule is uniform in the two digest arguments. -/
def BudgetFits (brain terms epoch : Bits) (rows : Caps) : Prop :=
  num epoch = 100 ∧ Covers
    (fun _ _ _ asset spent n free =>
      asset = 7 ∧ spent = 0 ∧ 1 ≤ n ∧ n ≤ 16 ∧ free = 26)
    brain terms epoch rows

def budgetRows (cap : Nat) : Caps :=
  .cons (bits 64 0) (bits 64 0) (bits 64 100)
    (.cons (bits 64 7) (bits 64 10) (bits 64 cap) .nil)

/-- With ten units reserved, a cap of 16 suffices and a cap of 15 fails. -/
theorem budget_iff (brain terms : Bits) (cap : Nat) (fits : cap < 2 ^ 64) :
    BudgetFits brain terms (bits 64 100) (budgetRows cap) ↔ 16 ≤ cap := by
  have row (n : Nat) : Pays 7 0 n 26 (budgetRows cap) ↔ SpendOk 0 n cap 26 10 := by
    rw [budgetRows, Pays, num_bits 64 0 (by decide), ite_eq_right (by decide), Pays,
      num_bits 64 7 (by decide), ite_eq_left rfl, num_bits 64 _ fits, num_bits 64 10 (by decide)]
  constructor
  · intro h
    have ok := (row 16).mp (h.2 7 0 16 26 ⟨rfl, rfl, by decide, by decide, rfl⟩)
    exact (Nat.zero_add 16) ▸ ok.1
  · intro big
    refine ⟨num_bits 64 100 (by decide), ?_⟩
    intro a e n f proposal
    obtain ⟨rfl, rfl, _, bound, rfl⟩ := proposal
    rw [row]
    unfold SpendOk
    omega

#assert_std_axioms num_bits pays_word budget_iff

end PanZk.Zkvm.SolanaSquared.Sovereign.SpendPolicy
