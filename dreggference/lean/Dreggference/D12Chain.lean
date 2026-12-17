-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.D12Room

/-!
# Retained exit tickets on chain

The `DRGPOOL5` arms `RETAIN_POOL5_PAYWORD` (118) and `SPEND_POOL5_TICKET` (119) of
dreggference-program (`src/coreceipt_flash/pool5_ledger.rs`) admit an append with
`D12Room.step64`, linked from this project's C through dreggference-d12, passing as the
capacity the pool's `4 ^ depth` positions less `spendLeaves` for every ticket outstanding after
the append (`reserved`). The chain has no checkpoint, so `D12Room.room` is not asked there.

The two theorems below are about `D12Room.admit`, which `step64_eq` equates with the linked
word function. They say that an admitted append leaves every outstanding ticket its three
positions, and that the spend releasing a ticket is then never refused for a full tree. What a
ticket count or a leaf count is remains the program's: it reads `next_leaf_index` from the pool
account and the count from the pool's `DRGP5LG1` ledger account.
-/
namespace Dreggference.D12Chain
open D12Room
set_option autoImplicit false

/-- The positions an append may fill while `t` tickets are outstanding after it. -/
def reserved (cap t : Nat) : Nat := cap - spendLeaves * t

/-- The capacity the program passes, `D12Room.reserved64` linked through dreggference-d12, is
`reserved`. -/
theorem reserved64_toNat (cap t : UInt64) :
    (reserved64 cap t).toNat = reserved cap.toNat t.toNat :=
  reserved64_eq cap t

private theorem credit_full {leaves cap n bal amount : Nat}
    (h : creditCode leaves cap n bal amount = 0) : leaves + n ≤ cap :=
  (creditCode_eq_zero.mp h).2.1

private theorem debit_full {scope root nonzero distinct unspent cms : Bool}
    {leaves cap n bal amount : Nat}
    (h : debitCode scope root nonzero distinct unspent cms leaves cap n bal amount = 0) :
    leaves + n ≤ cap :=
  (debitCode_eq_zero.mp h).2.2.2.2.2.2.1

/-- An admitted append fits the capacity it was given. -/
theorem admit_fits {a : Facts} (h : admit a = 0) : a.leaves + a.n ≤ a.cap := by
  unfold admit at h
  split at h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · exact credit_full h
  · split at h
    · split at h
      · cases h
      · split at h
        · cases h
        · exact debit_full h
    · cases h

/-- An append of at least one leaf admitted under `reserved c t` leaves `spendLeaves`
positions of `c` for each of the `t` tickets outstanding after it. The program discharges
`0 < a.n`: a collection appends its proceeds (and its refund when there is one), and a spend
passes its three output commitments. -/
theorem reserve_kept {a : Facts} {c t : Nat} (pos : 0 < a.n)
    (h : admit { a with cap := reserved c t } = 0) :
    a.leaves + a.n + spendLeaves * t ≤ c := by
  have := admit_fits h
  simp only [reserved] at this
  omega

private theorem debit_seven {scope root nonzero distinct unspent cms : Bool}
    {leaves cap n bal amount : Nat}
    (h : debitCode scope root nonzero distinct unspent cms leaves cap n bal amount = 7) :
    cap < leaves + n := by
  unfold debitCode at h
  repeat' (first | (split at h <;> try omega) | omega)

/-- While `leaves + spendLeaves * t ≤ c` holds with `t` tickets outstanding, the three-output
spend that releases one of them is not refused for a full tree when it is asked with the
capacity `reserved c (t - 1)` of the tickets left after it. `room` holds after every append of
arms 118 and 119 by `reserve_kept`. The pool's other appending arms (97, 98, 99, 102, 103, 115,
116) do not read the ledger account and do not ask for the reservation; on a pool they fill to
within `spendLeaves * t` positions of its capacity, `room` is not discharged. -/
theorem release_fits {a : Facts} {c t : Nat} (spend : a.kind = 1) (three : a.n = spendLeaves)
    (held : 0 < t) (room : a.leaves + spendLeaves * t ≤ c) :
    admit { a with cap := reserved c (t - 1) } ≠ 7 := by
  intro h
  simp only [admit, spend, three] at h
  simp only [Nat.one_ne_zero, ↓reduceIte, true_or, true_and, Nat.reduceEqDiff, false_and] at h
  split at h
  · cases h
  · have := debit_seven h
    simp only [reserved] at this
    have : spendLeaves * t = spendLeaves * (t - 1) + spendLeaves := by
      cases t with
      | zero => omega
      | succ k => simp [Nat.mul_succ]
    omega

end Dreggference.D12Chain
