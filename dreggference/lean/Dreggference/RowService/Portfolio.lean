-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.RowService.Adversary
/-!
Aggregate cash accounting under adaptive stopping. This is a safety
bound on the proposed admission policy. It is not expected utility.
-/
namespace Dreggference.RowService.Portfolio
open Adversary
set_option autoImplicit false

def committed (a : Account) := a.costs + a.exposure + a.margin

theorem combine (p : Policy) (s : State) (h : Safe p s) (ids : List Nat) :
    (ids.map fun i => committed (s.account i)).sum ≤
      receipts s ids + (ids.map p.risk).sum := by
  induction ids with
  | nil => exact Nat.le_refl 0
  | cons i is ih =>
    have one : committed (s.account i) ≤ (s.account i).received + p.risk i := h.2 i
    simp only [receipts, List.map_cons, List.sum_cons] at *
    omega

/-- No arbitrary stopping decision, order or change of participant can
    take the aggregate beyond the authorization plus *total* risk. The
    same result holds for a set selected after observing the execution. -/
theorem cap (p : Policy) (env : Nat → State → Event) (n : Nat)
    (ids : List Nat) (uniq : ids.Nodup) :
    (ids.map fun i => committed ((play p env n).account i)).sum ≤
      p.budget + (ids.map p.risk).sum := by
  have backed := prefix_backing p env n ids uniq
  exact Nat.le_trans (combine p _ (adaptive_safety p env n) ids)
    (Nat.add_le_add_right (Nat.le_trans backed.1 backed.2) _)

/-- Limiting risk per identity alone is insufficient for an open set.
    Use a single total risk ceiling, or zero for unnamed participants. -/
theorem global_cap {p : Policy} {risk : Nat}
    (authorized : ∀ ids : List Nat, ids.Nodup → (ids.map p.risk).sum ≤ risk)
    (env : Nat → State → Event) (stop : (Nat → State) → Nat)
    (select : State → List Nat) (uniq : ∀ s, (select s).Nodup) :
    let s := play p env (stop (play p env))
    ((select s).map fun i => committed (s.account i)).sum ≤ p.budget + risk := by
  intro s
  exact Nat.le_trans (cap p env _ _ (uniq s))
    (Nat.add_le_add_left (authorized _ (uniq s)) _)

/-- If every identity has a positive allowance, no total ceiling bounds the
    allowances of all duplicate-free identity sets, so `global_cap`'s
    `authorized` premise cannot hold for that policy. -/
theorem per_identity_unbounded (p : Policy) (positive : ∀ i, 0 < p.risk i) :
    ¬ ∃ risk, ∀ ids : List Nat, ids.Nodup → (ids.map p.risk).sum ≤ risk := by
  rintro ⟨risk, bounded⟩
  have count (xs : List Nat) : xs.length ≤ (xs.map p.risk).sum := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have one := positive x
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
  have total := bounded (List.range (risk+1)) List.nodup_range
  have least := count (List.range (risk+1))
  rw [List.length_range] at least
  omega

/-- A closer risking only packet fees can try exactly 29 times at
    the fixture base fee under a fresh 145,000 lamport loss limit.
    This count does not include any unreserved durable outlay. -/
theorem packet_limit (n : Nat) : n * 5000 ≤ 145000 ↔ n ≤ 29 := by omega

end Dreggference.RowService.Portfolio
