-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.D12Room

/-!
# Retained exit tickets on chain

Every `DRGPOOL5` instruction of dreggference-program that appends to the tree (97, 98, 100,
101, 102, 103, 115, 116, and the ticket arms 118 and 119 in `src/coreceipt_flash/pool5_ledger.rs`)
admits its append with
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

/-- An append admitted under `reserved c t` leaves `spendLeaves` positions of `c` for each of the
`t` tickets outstanding after it, when it appends at least one leaf or the room already held
before it. Every appending instruction of the program is admitted this way, so `fits` is
discharged by induction over the pool's appends from the empty tree (where `t = 0`): an append
with no leaf leaves the tree as the previous admitted append left it. -/
theorem reserve_kept {a : Facts} {c t : Nat} (fits : 0 < a.n ∨ a.leaves + spendLeaves * t ≤ c)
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
every appending instruction by `reserve_kept`. -/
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
