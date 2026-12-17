-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.TabEscrow
import Dreggference.RowService.Handoff

/-!
Can an operator take an earned prefix while a deputy is still checking
the next group? For DRGTAB01, ask two different questions.

* Can the same later voucher still advance the tab? Compare the complete
  successor ledger under any subsequent actions. Intermediate observations
  and the response to a stale claim can differ.
* Can each recipient still receive the same total? Compare the actual
  split before token transfers and any recipient-specific fallback.

These results concern adjacent claims on one open tab, with fixed terms.
They assume neither a particular hash function nor a dispatch deadline.
The one-shot ETH InferenceLease closes on collection and has a different
transition. A voucher alone never attests the work that earned it.
-/
namespace Dreggference.ClaimOrder

open TabEscrow VaultInvariants
open RowService.Handoff (MonotonePrice split_neutral)
set_option autoImplicit false

variable {D : Type} [DecidableEq D] {H : D → D} {cap i j : Nat}
  {e : Escrow D} {x y : D} {lo hi : Escrow D × Nat}

/-- Two individually admissible vouchers. Taking the lower first preserves
the higher exactly when the latter extends the former. The gross transfers
then add to the single higher transfer, including from a nonzero cursor. -/
theorem preserves_iff
    (left : claim H cap e i x = some lo) (right : claim H cap e j y = some hi)
    (later : i < j) :
    (∃ rest, claim H cap lo.1 j y = some (hi.1, rest) ∧ lo.2 + rest = hi.2) ↔
      iter H (j - i) y = x := by
  obtain ⟨⟨li, _, _, _⟩, rfl⟩ := claim_some left
  obtain ⟨⟨_, bound, gap, _⟩, rfl⟩ := claim_some right
  constructor
  · rintro ⟨_, accepted, _⟩
    exact (claim_some accepted).1.2.2.2
  · intro extendsChain
    have ok : Admissible H cap (advance e i x) j y :=
      ⟨later, bound, show j - i ≤ cap by omega, extendsChain⟩
    have sum : (i - e.settledTick) * e.unitPrice + (j - i) * e.unitPrice =
        (j - e.settledTick) * e.unitPrice := by
      rw [← Nat.add_mul, show i - e.settledTick + (j - i) = j - e.settledTick by omega]
    refine ⟨(j - i) * e.unitPrice, ?_, sum⟩
    rw [claim_of_admissible ok]
    simp only [advance, Nat.add_assoc, sum]

/-- Incompatible vouchers accepted from the same cursor give an actual
collision witness. No need to assume the deputy has the payer's seed. -/
theorem incompatible_collision
    (left : claim H cap e i x = some lo) (right : claim H cap e j y = some hi)
    (later : i < j) (different : iter H (j-i) y ≠ x) :
    ∃ c, extractCollision H (i-e.settledTick) (iter H (j-i) y) x = some c ∧
      IsChainCollision H (i-e.settledTick) (iter H (j-i) y) x c := by
  obtain ⟨⟨li, _, _, ax⟩, _⟩ := claim_some left
  have meet : iter H (i-e.settledTick) (iter H (j-i) y) = iter H (i-e.settledTick) x := by
    rw [← iter_add, show i-e.settledTick + (j-i) = j-e.settledTick by omega, ax]
    exact (claim_some right).1.2.2.2
  have found := extractCollision_sound H _ _ _ different meet
  cases eq : extractCollision H (i-e.settledTick) (iter H (j-i) y) x with
  | none => rw [eq] at found; contradiction
  | some c => rw [eq] at found; exact ⟨c, rfl, found⟩

/-- If the deputy completes first, a delayed lower voucher is stale.
After both requests every common suffix sees exactly the same ledger. -/
theorem same_continuations
    (left : claim H cap e i x = some lo) (right : claim H cap e j y = some hi)
    (later : i < j) (chain : iter H (j-i) y = x)
    (grace : Nat) (tail : List (Action D)) :
    run H cap grace ⟨e, none⟩ (.claim i x :: .claim j y :: tail) =
    run H cap grace ⟨e, none⟩ (.claim j y :: .claim i x :: tail) := by
  obtain ⟨_, after, _⟩ := (preserves_iff left right later).mpr chain
  have stale : i ≤ hi.1.settledTick := by rw [(claim_some right).2]; exact Nat.le_of_lt later
  simp only [run, step, left, right, Option.map_some, Option.getD_some, after,
    stale_refused H cap hi.1 i x stale, Option.map_none, Option.getD_none]

/-- Example with the existing default rate on a non-DREGG mint, no
creator fee, and a price of four atomic units per tick. -/
def current (gross : Nat) : PaymentSplit :=
  computePaymentSplit deployedBpsDenom gross false deployedTreasuryBps 0

def add (a b : PaymentSplit) : PaymentSplit :=
  ⟨a.creatorRoyalty + b.creatorRoyalty, a.workerPayout + b.workerPayout,
    a.treasuryPayout + b.treasuryPayout⟩

/- Two claims of gross 4 pay the worker 8 and the treasury nothing; one
claim of gross 8 pays 7 and 1. -/
example : add (current 4) (current 4) = ⟨0,8,0⟩ ∧ current 8 = ⟨0,7,1⟩ := by decide

/-! A different policy, if closing over a prefix must be invisible to
each payee. Use the existing RowService.Handoff interval pricing law on
three cumulative curves. Pin the rates, mint class and recipients for
the whole tab. This is a specification, not a change to the chain. -/

structure Tariff where
  denom : Nat
  isDregg : Bool
  treasury : Nat
  royalty : Nat
  positive : 0 < denom
  treasBound : treasury ≤ denom
  royBound : royalty ≤ denom

def owed (p : Tariff) (gross : Nat) :=
  computePaymentSplit p.denom gross p.isDregg p.treasury p.royalty

/-- The rounded fee and the remainder both grow with the base.
In particular the subtractions in the interval rule cannot underflow. -/
private theorem fee_mono {a b r d : Nat} (le : a ≤ b) (pos : 0 < d) (bound : r ≤ d) :
    a*r/d ≤ b*r/d ∧ a - a*r/d ≤ b - b*r/d := by
  have gap : b*r/d < a*r/d + (b-a) + 1 := by
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    calc
      b*r = a*r + (b-a)*r := by rw [← Nat.add_mul, Nat.add_sub_of_le le]
      _ < (a*r/d + 1)*d + (b-a)*d := by
        apply Nat.add_lt_add_of_lt_of_le _ (Nat.mul_le_mul_left _ bound)
        rw [Nat.mul_comm _ d]
        exact Nat.lt_mul_div_succ _ pos
      _ = _ := by rw [← Nat.add_mul, show a*r/d + 1 + (b-a) = a*r/d + (b-a) + 1 by omega]
  exact ⟨Nat.div_le_div_right (Nat.mul_le_mul_right r le), by omega⟩

theorem all_grow (p : Tariff) :
    MonotonePrice (fun n => (owed p n).creatorRoyalty) ∧
    MonotonePrice (fun n => (owed p n).workerPayout) ∧
    MonotonePrice (fun n => (owed p n).treasuryPayout) := by
  have h (a b : Nat) (le : a ≤ b) := fee_mono le p.positive p.royBound
  refine ⟨fun a b le => (h a b le).1, ?_, ?_⟩
  · intro a b le
    have net := (h a b le).2
    have worker := (fee_mono net p.positive p.treasBound).2
    cases e : p.isDregg <;> simp only [owed, computePaymentSplit, e, Bool.false_eq_true,
      ite_false, ite_true, Nat.sub_zero] <;> assumption
  · intro a b le
    have treas := (fee_mono (h a b le).2 p.positive p.treasBound).1
    cases e : p.isDregg <;> simp [owed, computePaymentSplit, e, treas]

def interval (p : Tariff) (a b : Nat) : PaymentSplit :=
  ⟨(owed p b).creatorRoyalty - (owed p a).creatorRoyalty,
   (owed p b).workerPayout - (owed p a).workerPayout,
   (owed p b).treasuryPayout - (owed p a).treasuryPayout⟩

/-- If each prefix has to leave every party with exactly its one-shot
entitlement, the next transfer vector is forced. -/
theorem forced (p : Tariff) {a b : Nat} (le : a ≤ b) (v : PaymentSplit) :
    add (owed p a) v = owed p b ↔ v = interval p a b := by
  obtain ⟨hr, hw, ht⟩ := all_grow p
  have r := hr a b le
  have w := hw a b le
  have t := ht a b le
  dsimp only at r w t
  cases v
  unfold interval
  generalize owed p a = sa, owed p b = sb at r w t ⊢
  cases sa
  cases sb
  simp only [add, PaymentSplit.mk.injEq] at r w t ⊢
  omega

theorem neutral (p : Tariff) {a b c : Nat} (ab : a ≤ b) (bc : b ≤ c) :
    add (interval p a b) (interval p b c) = interval p a c := by
  obtain ⟨hr, hw, ht⟩ := all_grow p
  simp only [add, interval, PaymentSplit.mk.injEq]
  exact ⟨split_neutral hr a b c 0 0 ab bc, split_neutral hw a b c 0 0 ab bc,
    split_neutral ht a b c 0 0 ab bc⟩

/-- Connect the proposed payment to the gross delta from the actual
tab operation. This also covers a tab with prior settled ticks. -/
theorem exact_debit (p : Tariff) (ok : claim H cap e i x = some lo) :
    (interval p e.paid lo.1.paid).totalSum = lo.2 := by
  have total (n : Nat) : (owed p n).totalSum = n :=
    payment_split_conserves_total p.isDregg p.positive p.royBound p.treasBound
  have after : lo.1.paid = e.paid + lo.2 := by rw [(claim_some ok).2]; rfl
  have balance := (forced p (show e.paid ≤ lo.1.paid by omega)
    (interval p e.paid lo.1.paid)).mpr rfl
  have sum := congrArg PaymentSplit.totalSum balance
  have start := total e.paid
  have finish := total lo.1.paid
  simp only [PaymentSplit.totalSum, add] at *
  omega

#assert_std_axioms preserves_iff incompatible_collision same_continuations
  all_grow forced neutral exact_debit

end Dreggference.ClaimOrder
