-- SPDX-License-Identifier: AGPL-3.0-or-later
/-!
# Scalar decisions of the local D12 ledger

Two decisions of dreggfi_router are made here and nowhere else: whether a
checkpoint has room, and whether a private purchase from a note is
admitted. dreggference-sdk/build.rs compiles this file by itself and
links `room64`, `split64` and `onward64`. The Rust has no copy of either
rule, and its three size limits are printed from `leaves`, `markers` and
`memos` by D12RoomRust.lean in the same build.

The theorems relate each exported machine-word function to its statement
over natural numbers. They say nothing about how the host counts leaves,
markers, frames and tickets, or about what a note is worth. Those remain
the host's and the spend proof's.

This file imports nothing, so that the build needs only the toolchain.
-/
namespace Dreggference.D12Room
set_option autoImplicit false

/-- Sizes one checkpoint may reach. -/
def leaves : Nat := 8192
def markers : Nat := 16384
def memos : Nat := 2048

/-- What one three-output spend appends. A cash-out publishes no frame. -/
def spendLeaves : Nat := 3
def spendMarkers : Nat := 2
def spendFrames : Nat := 2

/-- Every outstanding ticket keeps one whole private spend available. -/
def room (l n m t : Nat) : Prop :=
  l ≤ leaves ∧ n ≤ markers ∧ m ≤ memos ∧
  t ≤ (memos - m) / spendFrames ∧ t ≤ (leaves - l) / spendLeaves ∧
  t ≤ (markers - n) / spendMarkers

instance (l n m t : Nat) : Decidable (room l n m t) := by
  unfold room; infer_instance

/-- The linked decision. No difference is taken before its bound holds. -/
@[export dww_d12_room]
def room64 (l n m t : UInt64) : UInt8 :=
  if l ≤ 8192 then
    if n ≤ 16384 then
      if m ≤ 2048 then
        if t ≤ (2048 - m) / 2 ∧ t ≤ (8192 - l) / 3 ∧ t ≤ (16384 - n) / 2 then 1 else 0
      else 0
    else 0
  else 0

theorem room64_iff (l n m t : UInt64) :
    room64 l n m t = 1 ↔ room l.toNat n.toNat m.toNat t.toNat := by
  unfold room64 room leaves markers memos spendLeaves spendMarkers spendFrames
  split
  · rename_i hl
    split
    · rename_i hn
      split
      · rename_i hm
        have l' := UInt64.le_iff_toNat_le.mp hl
        have n' := UInt64.le_iff_toNat_le.mp hn
        have m' := UInt64.le_iff_toNat_le.mp hm
        simp only [UInt64.le_iff_toNat_le, UInt64.toNat_div, UInt64.toNat_sub_of_le _ _ hl,
          UInt64.toNat_sub_of_le _ _ hn, UInt64.toNat_sub_of_le _ _ hm] at *
        split <;> simp_all
      · rename_i hm
        have m' := mt UInt64.le_iff_toNat_le.mpr hm
        simp at m' ⊢
        omega
    · rename_i hn
      have n' := mt UInt64.le_iff_toNat_le.mpr hn
      simp at n' ⊢
      omega
  · rename_i hl
    have l' := mt UInt64.le_iff_toNat_le.mpr hl
    simp at l' ⊢
    omega

/-- Using a ticket privately takes exactly what the ticket held. -/
theorem consume_ticket (l n m t : Nat) :
    room l n m (t + 1) ↔
      room (l + spendLeaves) (n + spendMarkers) (m + spendFrames) t := by
  unfold room leaves markers memos spendLeaves spendMarkers spendFrames
  omega

/-- A held ticket can still be used either way: a cash-out, which
publishes no frame, or a private payment. -/
theorem cash_or_private {l n m t : Nat} (before : room l n m (t + 1)) :
    room (l + spendLeaves) (n + spendMarkers) m t ∧
    room (l + spendLeaves) (n + spendMarkers) (m + spendFrames) t := by
  refine ⟨?_, (consume_ticket l n m t).mp before⟩
  unfold room leaves markers memos spendLeaves spendMarkers spendFrames at *
  omega

/-- A purchase pays a positive amount and leaves positive change. -/
def Payable (balance amount : Nat) : Prop := 0 < amount ∧ amount < balance

/-- An agent's purchase also stays within its cap, a 24-bit Bushel debit. -/
def Admitted (balance amount cap : Nat) : Prop :=
  Payable balance amount ∧ amount ≤ cap ∧ cap < 16777216

instance (balance amount : Nat) : Decidable (Payable balance amount) := by
  unfold Payable; infer_instance
instance (balance amount cap : Nat) : Decidable (Admitted balance amount cap) := by
  unfold Admitted; infer_instance

/-- The payer's change, or zero when the split is refused. -/
@[export dww_d12_split]
def split64 (balance amount : UInt64) : UInt64 :=
  if 0 < amount ∧ amount < balance then balance - amount else 0

/-- The payer's change under an agent cap, or zero when refused. -/
@[export dww_d12_onward]
def onward64 (balance amount cap : UInt64) : UInt64 :=
  if amount ≤ cap ∧ cap < 16777216 then split64 balance amount else 0

theorem split64_iff (balance amount : UInt64) :
    split64 balance amount ≠ 0 ↔ Payable balance.toNat amount.toNat := by
  unfold split64 Payable
  split
  · rename_i h
    have lt := UInt64.lt_iff_toNat_lt.mp h.2
    have pos := UInt64.lt_iff_toNat_lt.mp h.1
    have sub := UInt64.toNat_sub_of_le balance amount (UInt64.le_of_lt h.2)
    have ne : balance - amount ≠ 0 := by
      intro z
      have := congrArg UInt64.toNat z
      simp [sub] at this
      omega
    simp at pos
    exact ⟨fun _ => ⟨pos, lt⟩, fun _ => ne⟩
  · rename_i h
    simp only [ne_eq, not_true_eq_false, false_iff]
    intro s
    exact h ⟨UInt64.lt_iff_toNat_lt.mpr (by simpa using s.1), UInt64.lt_iff_toNat_lt.mpr s.2⟩

/-- Payment and change are the whole note. -/
theorem split64_sum {balance amount : UInt64} (ok : split64 balance amount ≠ 0) :
    amount.toNat + (split64 balance amount).toNat = balance.toNat := by
  have s := (split64_iff balance amount).mp ok
  have lt : amount < balance := UInt64.lt_iff_toNat_lt.mpr s.2
  have pos : 0 < amount := UInt64.lt_iff_toNat_lt.mpr (by simpa using s.1)
  simp only [split64, pos, lt, and_self, ↓reduceIte,
    UInt64.toNat_sub_of_le balance amount (UInt64.le_of_lt lt)]
  have below : amount.toNat < balance.toNat := s.2
  omega

theorem onward64_iff (balance amount cap : UInt64) :
    onward64 balance amount cap ≠ 0 ↔ Admitted balance.toNat amount.toNat cap.toNat := by
  unfold onward64 Admitted
  split
  · rename_i h
    have le := UInt64.le_iff_toNat_le.mp h.1
    have lt := UInt64.lt_iff_toNat_lt.mp h.2
    simp at lt
    simp [split64_iff, le, lt]
  · rename_i h
    simp only [ne_eq, not_true_eq_false, false_iff]
    intro a
    exact h ⟨UInt64.le_iff_toNat_le.mpr a.2.1, UInt64.lt_iff_toNat_lt.mpr (by simpa using a.2.2)⟩

/-- An admitted purchase returns the change of its split. -/
theorem onward64_eq {balance amount cap : UInt64} (ok : onward64 balance amount cap ≠ 0) :
    onward64 balance amount cap = split64 balance amount := by
  unfold onward64 at ok ⊢
  split <;> simp_all

/-! ## Admission of one append

ChainShieldedPool asks one of the two functions below before it changes
anything. The host supplies the facts that need its sets: whether the
statement's scope is this pool's, whether its root is in the recent or
checkpoint ring, and whether the burned nullifiers are nonzero, distinct
and unspent, and the output commitments nonzero. The arithmetic and the
order of the checks are decided here. Zero admits; any other value names
the first failing check, and the Rust maps each value to one error:

* 1 a zero credit, 2 another pool's scope, 3 an unknown root,
* 4 a zero nullifier, 5 a repeated nullifier, 6 a spent nullifier,
* 7 a full tree, 8 a vault below the debit, 9 a zero output commitment,
* 10 a vault balance past `2^64 - 1`. -/

/-- A credit of `amount` into `n` new leaves of an asset holding `bal`. -/
def creditCode (leaves cap n bal amount : Nat) : Nat :=
  if amount = 0 then 1
  else if cap < leaves + n then 7
  else if 2 ^ 64 ≤ bal + amount then 10
  else 0

/-- Burn nullifiers, append `n` leaves and pay `amount` out of `bal`. -/
def debitCode (scope root nonzero distinct unspent cms : Bool)
    (leaves cap n bal amount : Nat) : Nat :=
  if !scope then 2
  else if !root then 3
  else if !nonzero then 4
  else if !distinct then 5
  else if !unspent then 6
  else if bal < amount then 8
  else if cap < leaves + n then 7
  else if !cms then 9
  else 0

theorem creditCode_eq_zero {leaves cap n bal amount : Nat} :
    creditCode leaves cap n bal amount = 0 ↔
      0 < amount ∧ leaves + n ≤ cap ∧ bal + amount < 2 ^ 64 := by
  unfold creditCode
  by_cases h1 : amount = 0 <;> by_cases h2 : cap < leaves + n <;>
    by_cases h3 : 2 ^ 64 ≤ bal + amount <;> simp [h1, h2, h3] <;> omega

theorem debitCode_eq_zero {scope root nonzero distinct unspent cms : Bool}
    {leaves cap n bal amount : Nat} :
    debitCode scope root nonzero distinct unspent cms leaves cap n bal amount = 0 ↔
      scope ∧ root ∧ nonzero ∧ distinct ∧ unspent ∧ amount ≤ bal ∧
        leaves + n ≤ cap ∧ cms := by
  unfold debitCode
  by_cases h1 : bal < amount <;> by_cases h2 : cap < leaves + n <;>
    cases scope <;> cases root <;> cases nonzero <;> cases distinct <;> cases unspent <;>
    cases cms <;> simp [h1, h2] <;> omega

/-- The linked credit decision. No sum is formed before its bound holds. -/
@[export dww_d12_credit]
def credit64 (leaves cap n bal amount : UInt64) : UInt8 :=
  if amount = 0 then 1
  else if cap < n ∨ cap - n < leaves then 7
  else if 18446744073709551615 - bal < amount then 10
  else 0

/-- The linked debit decision. A nonzero byte stands for a true fact. -/
@[export dww_d12_debit]
def debit64 (scope root nonzero distinct unspent cms : UInt8)
    (leaves cap n bal amount : UInt64) : UInt8 :=
  if scope = 0 then 2
  else if root = 0 then 3
  else if nonzero = 0 then 4
  else if distinct = 0 then 5
  else if unspent = 0 then 6
  else if bal < amount then 8
  else if cap < n ∨ cap - n < leaves then 7
  else if cms = 0 then 9
  else 0

private theorem full64 (leaves cap n : UInt64) :
    (cap < n ∨ cap - n < leaves) ↔ cap.toNat < leaves.toNat + n.toNat := by
  by_cases h : cap < n
  · have := UInt64.lt_iff_toNat_lt.mp h
    simp only [h, true_or, true_iff]
    omega
  · have le : n ≤ cap := UInt64.le_iff_toNat_le.mpr (by
      have := mt UInt64.lt_iff_toNat_lt.mpr h
      omega)
    have := UInt64.le_iff_toNat_le.mp le
    simp only [h, false_or, UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le cap n le]
    omega

private theorem wrap64 (bal amount : UInt64) :
    18446744073709551615 - bal < amount ↔ 2 ^ 64 ≤ bal.toNat + amount.toNat := by
  have top : bal ≤ 18446744073709551615 := UInt64.le_iff_toNat_le.mpr (by
    have := bal.toNat_lt
    simp only [UInt64.reduceToNat]
    omega)
  rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le _ _ top]
  simp only [UInt64.reduceToNat]
  have := bal.toNat_lt
  omega

theorem credit64_eq (leaves cap n bal amount : UInt64) :
    (credit64 leaves cap n bal amount).toNat =
      creditCode leaves.toNat cap.toNat n.toNat bal.toNat amount.toNat := by
  have zero : amount = 0 ↔ amount.toNat = 0 := by
    rw [← UInt64.toNat_inj]; rfl
  unfold credit64 creditCode
  simp only [zero, full64, wrap64]
  split <;> (try split) <;> (try split) <;> rfl

theorem debit64_eq (scope root nonzero distinct unspent cms : UInt8)
    (leaves cap n bal amount : UInt64) :
    (debit64 scope root nonzero distinct unspent cms leaves cap n bal amount).toNat =
      debitCode (scope ≠ 0) (root ≠ 0) (nonzero ≠ 0) (distinct ≠ 0) (unspent ≠ 0) (cms ≠ 0)
        leaves.toNat cap.toNat n.toNat bal.toNat amount.toNat := by
  unfold debit64 debitCode
  simp only [full64]
  simp only [UInt64.lt_iff_toNat_lt, decide_not, Bool.not_not, decide_eq_true_eq]
  by_cases a : scope = 0 <;> by_cases b : root = 0 <;> by_cases c : nonzero = 0 <;>
    by_cases d : distinct = 0 <;> by_cases e : unspent = 0 <;> by_cases f : cms = 0 <;>
    simp [a, b, c, d, e, f] <;> split <;> (try split) <;> rfl

end Dreggference.D12Room
