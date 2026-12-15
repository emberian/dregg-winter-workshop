-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.RowService.Handoff

/-!
# Funding the interval alternative

Each admission ring-fences the maximum *unfinished* entitlement, even
when the quote covers a success. The last packet must release the service
payment and settle any outstanding claims atomically. On success the line
returns with a premium, on abandonment only unused backing returns.
These events model net cash available for new admissions. Entitlements,
rent advances and cleanup bonds have distinct owners. The schedule is a
stress scenario, not a probability distribution or an on-chain policy.
-/
namespace Dreggference.RowService.Underwriting
set_option autoImplicit false

/-- Amount ring-fenced per active job. The terminal service fee funds the
    last jump. Earlier redemptions are credited against that same fee. -/
def cover : Nat := Handoff.protocolCurve 28

theorem enough (auth : Handoff.Receipt → Bool) (actors : List Nat) (unique : actors.Nodup)
    (rs : List Handoff.Receipt)
    (unfinished : (Handoff.run auth Handoff.protocolCurve 29 Handoff.empty rs).cursor < 29) :
    Handoff.sumAt (Handoff.run auth Handoff.protocolCurve 29 Handoff.empty rs) actors ≤ cover :=
  Handoff.unfinished_bound auth actors unique rs unfinished

/-- If some prefix claims have already been paid, take exactly that amount
    from the fee to replenish insurance. Paying the whole fee again overpays. -/
theorem reimburse {draw total : Nat} (h : draw ≤ cover) (ht : cover ≤ total) :
    draw + (total - draw) = total ∧ cover - draw + draw = cover := by omega

structure Flow where
  incoming : Nat
  outgoing : Nat
  deriving Repr

def run (cash : Nat) : List Flow → Option Nat
  | [] => some cash
  | e :: es => if e.outgoing ≤ cash + e.incoming then
      run (cash + e.incoming - e.outgoing) es else none

/-- Required initial liquidity, computed backwards in one pass. -/
def need : List Flow → Nat
  | [] => 0
  | e :: es => e.outgoing + need es - e.incoming

theorem exact_requirement (cash : Nat) (events : List Flow) :
    (run cash events).isSome = true ↔ need events ≤ cash := by
  induction events generalizing cash with
  | nil => simp [run, need]
  | cons e es ih =>
    rw [run, need]
    split
    · rw [ih]; omega
    · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
      omega

/-- No prefix can go insolvent when the whole trace is funded. -/
theorem every_prefix (cash : Nat) (front rest : List Flow) (h : need (front ++ rest) ≤ cash) :
    (run cash front).isSome = true := by
  rw [exact_requirement]
  apply Nat.le_trans _ h
  clear h
  induction front with
  | nil => exact Nat.zero_le _
  | cons e es ih =>
    rw [List.cons_append, need, need]
    omega

def reserve : Flow := ⟨0, cover⟩
def success (premium : Nat) : Flow := ⟨cover + premium, 0⟩
def defaulted : Flow := ⟨0, 0⟩

theorem concurrent (n : Nat) : need (List.replicate n reserve) = n * cover := by
  induction n with
  | zero => simp [need]
  | succ n ih =>
    rw [List.replicate_succ, need, ih, Nat.succ_mul]
    simp [reserve, Nat.add_comm]

/-- For nineteen successes per maximal loss, premiums must cover one
    280,000-lamport shortfall, even before operating expenses. -/
theorem illustrative_floor (p : Nat) : cover ≤ 19*p ↔ 14737 ≤ p := by
  change 280000 ≤ 19*p ↔ _
  omega

def wins : List Flow := (List.replicate 19 [reserve, success 14737]).flatten

/-- Identical outcomes and premiums, different drawdown. One line handles
    all successes first. An early loss needs a second line to keep serving. -/
theorem order_matters :
    need (wins ++ [reserve, defaulted]) = 280000 ∧
    need ([reserve, defaulted] ++ wins) = 560000 ∧
    run 280000 (wins ++ [reserve, defaulted]) = some 280003 ∧
    run 280000 ([reserve, defaulted] ++ wins) = none := by decide

/-- Even a single unfunded interval can exceed all cleanup penalties.
    In particular the reserve principal cannot be promised twice. -/
theorem no_bond_reuse : cover > 25000 ∧ cover - 25000 = 255000 := by decide

end Dreggference.RowService.Underwriting
