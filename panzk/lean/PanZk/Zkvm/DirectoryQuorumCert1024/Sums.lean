-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tactics.StdAxioms

/-!
# Finite sums of naturals

`sumTo n f` is `f 0 + … + f (n - 1)`. The regions of the certificate add along their lanes from the
first on (`sumTo_succ_front`); what they add is read back by index (`sumTo_congr`, `sumTo_append`,
`sumTo_add`).
-/

namespace PanZk.Zkvm.QuorumCertBook

set_option autoImplicit false

def sumTo : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumTo n f + f n

theorem sumTo_zero (f : Nat → Nat) : sumTo 0 f = 0 := rfl

theorem sumTo_succ (n : Nat) (f : Nat → Nat) : sumTo (n + 1) f = sumTo n f + f n := rfl

theorem sumTo_one (f : Nat → Nat) : sumTo 1 f = f 0 := by
  show 0 + f 0 = f 0
  exact Nat.zero_add _

theorem sumTo_congr {f g : Nat → Nat} : ∀ {n : Nat}, (∀ k, k < n → f k = g k) → sumTo n f = sumTo n g
  | 0, _ => rfl
  | n + 1, h => by
    show sumTo n f + f n = sumTo n g + g n
    rw [sumTo_congr (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]

/-- The first term, and the rest. -/
theorem sumTo_succ_front (f : Nat → Nat) : ∀ n, sumTo (n + 1) f = f 0 + sumTo n (fun k => f (k + 1))
  | 0 => by
    show 0 + f 0 = f 0 + 0
    omega
  | n + 1 => by
    show sumTo (n + 1) f + f (n + 1) = f 0 + (sumTo n (fun k => f (k + 1)) + f (n + 1))
    rw [sumTo_succ_front f n]
    omega

theorem sumTo_add (f g : Nat → Nat) : ∀ n, sumTo n (fun k => f k + g k) = sumTo n f + sumTo n g
  | 0 => rfl
  | n + 1 => by
    show sumTo n (fun k => f k + g k) + (f n + g n) = sumTo n f + f n + (sumTo n g + g n)
    rw [sumTo_add f g n]
    omega

theorem sumTo_append (f : Nat → Nat) (a : Nat) :
    ∀ b, sumTo (a + b) f = sumTo a f + sumTo b (fun k => f (a + k))
  | 0 => by
    show sumTo a f = sumTo a f + 0
    omega
  | b + 1 => by
    show sumTo (a + b) f + f (a + b) = sumTo a f + (sumTo b (fun k => f (a + k)) + f (a + b))
    rw [sumTo_append f a b]
    omega

theorem sumTo_le {f g : Nat → Nat} : ∀ {n : Nat}, (∀ k, k < n → f k ≤ g k) → sumTo n f ≤ sumTo n g
  | 0, _ => Nat.le_refl _
  | n + 1, h => by
    show sumTo n f + f n ≤ sumTo n g + g n
    exact Nat.add_le_add (sumTo_le (fun k hk => h k (Nat.lt_succ_of_lt hk))) (h n (Nat.lt_succ_self n))

/-- A sum of terms that are each at most `c`. -/
theorem sumTo_le_mul {f : Nat → Nat} {c : Nat} : ∀ {n : Nat}, (∀ k, k < n → f k ≤ c) →
    sumTo n f ≤ n * c
  | 0, _ => by
    show 0 ≤ 0 * c
    exact Nat.zero_le _
  | n + 1, h => by
    show sumTo n f + f n ≤ (n + 1) * c
    have h1 := sumTo_le_mul (n := n) (fun k hk => h k (Nat.lt_succ_of_lt hk))
    have h2 := h n (Nat.lt_succ_self n)
    rw [Nat.succ_mul]
    omega

end PanZk.Zkvm.QuorumCertBook

#assert_std_axioms PanZk.Zkvm.QuorumCertBook.sumTo_succ_front PanZk.Zkvm.QuorumCertBook.sumTo_append
  PanZk.Zkvm.QuorumCertBook.sumTo_add PanZk.Zkvm.QuorumCertBook.sumTo_congr
  PanZk.Zkvm.QuorumCertBook.sumTo_le_mul
